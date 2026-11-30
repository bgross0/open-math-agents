exec(open('/tmp/nt-alpha-scan.py').read().split('\nfor p in (r/')[0])
steps={s['id']:s for s in json.load(open('/tmp/finite-1052-fresh-1230.json'))['steps']}
import subprocess
repo='/home/zlab/GitHub/oma-submit-finite'
def git(*args):return subprocess.check_output(['git',*args],cwd=repo,text=True)
proofs={pathlib.Path(p).stem for p in git('ls-tree','-r','--name-only','62eca09b3c43b6915c7e87bc660b9fc18c3874b3','proofs').splitlines()}
paths=git('diff','--name-only','ec67c509c6fcd3aa0a02bcfe80bac455a79aaaac','62eca09b3c43b6915c7e87bc660b9fc18c3874b3','--','proofs/Erdos1052*').splitlines()
def split(s):
 out=[];start=0;dep=0
 for i,c in enumerate(s):
  if c in '([{⟨':dep+=1
  if c in ')]}⟩':dep-=1
  if c=='→' and dep==0:out.append(s[start:i]);start=i+1
 out.append(s[start:]);return [norm(v) for v in out]
out=[]
opensteps={i:s for i,s in steps.items() if not any(s.get(k) for k in ['solved','blocked','refuted']) and i not in proofs}
pieces={i:set(split(s['statement'])) for i,s in opensteps.items()}
for path in paths:
 src=pathlib.Path(path).stem
 if not re.search(r'\.H\d+$',src):continue
 parent,leaf=src.rsplit('.',1)
 raw=git('show','62eca09b3c43b6915c7e87bc660b9fc18c3874b3:reductions/'+parent+'.lean')
 raw=re.sub(r'/\-.*?\-/','',raw,flags=re.S);raw=re.sub(r'--[^\n]*','',raw)
 m=re.search(r'^def '+leaf+r'\s*:\s*Prop\s*:=\s*(.*?)(?=^(?:def|theorem|lemma|end|private|noncomputable)\b|\Z)',raw,re.M|re.S)
 if not m:continue
 sb=m[1]
 ss=set(split(sb))
 for id,ts in pieces.items():
  if len(ss)<len(ts) and ss<=ts:out.append({'id':id,'source':src,'body':steps[id]['statement'],'sourcebody':sb,'match':'weaker'})
json.dump(out,open('/tmp/finite-fresh-1230-weaker-candidates.json','w'),indent=2)
print('Fresh proofs',len(paths),'candidates',len(out))
for v in out:print(v['match'],v['id'],v['source'])
