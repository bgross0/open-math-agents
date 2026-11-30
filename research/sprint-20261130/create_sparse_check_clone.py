#!/usr/bin/env python3
import argparse,hashlib,json,re,subprocess
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('repo');ap.add_argument('proof');ap.add_argument('dest');a=ap.parse_args()
r=Path(a.repo).resolve();dest=Path(a.dest).resolve();start=r/a.proof
assert start.is_file() and not dest.exists()
mods={}
for folder,prefix,ns in [('reductions','R_','OMAReductions'),('statements','S_','OMAStatements')]:
 for p in sorted((r/folder).glob('*.lean')):
  mods[ns+'.'+prefix+re.sub(r'[^A-Za-z0-9]','_',p.stem)]=p
seen=set();todo=[start]
while todo:
 p=todo.pop()
 if p in seen:continue
 seen.add(p)
 for line in re.findall(r'^(?:public\s+|private\s+)?import\s+([^\n]+)',p.read_text(),re.M):
  for m in line.split('--')[0].split():
   if m.startswith(('OMAReductions.','OMAStatements.')):
    assert m in mods,m
    todo.append(mods[m])
paths=sorted(str(p.relative_to(r)) for p in seen)
base=subprocess.check_output(['git','-C',str(r),'rev-parse','HEAD'],text=True).strip()
subprocess.run(['git','clone','--quiet','--shared','--no-checkout',str(r),str(dest)],check=True)
subprocess.run(['git','-C',str(dest),'sparse-checkout','init','--no-cone'],check=True)
patterns=['/tools/','/data/','/.gitignore']+['/'+p for p in paths]
subprocess.run(['git','-C',str(dest),'sparse-checkout','set','--no-cone','--stdin'],input='\n'.join(patterns)+'\n',text=True,check=True)
subprocess.run(['git','-C',str(dest),'checkout','--quiet','--detach',base],check=True)
subprocess.run(['git','-C',str(dest),'reset','--quiet','--hard',base],check=True)
(dest/a.proof).parent.mkdir(parents=True,exist_ok=True);(dest/a.proof).write_bytes(start.read_bytes())
hashes={}
for p in paths:
 x=(r/p).read_bytes();y=(dest/p).read_bytes();assert x==y,p;hashes[p]=hashlib.sha256(x).hexdigest()
for p in ['tools/check.sh','tools/lint.py','data/catalog.json']:
 assert (r/p).read_bytes()==(dest/p).read_bytes(),p
(dest/'.oma').mkdir(exist_ok=True)
(dest/'.oma/import-closure.json').write_text(json.dumps({'base':base,'source':str(r),'files':hashes},indent=2)+'\n')
print(json.dumps({'dest':str(dest),'base':base,'files':len(paths),'bytes':sum((dest/p).stat().st_size for p in paths)}))
