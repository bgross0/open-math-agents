from pathlib import Path
import subprocess,hashlib,shutil,json,time,datetime
fc=Path('/home/zlab/.local/share/oma/formal-conjectures-sprint-finite')
for scope in ['oma-finite-pruned-q23.scope','oma-finite-primitive-mean.scope','oma-finite-primitive-mean-retry.scope','run-p3069548-i40774163.scope']:
 if subprocess.run(['systemctl','--user','is-active','--quiet',scope]).returncode==0:
  raise SystemExit('Refusing restoration while own checker active: '+scope)
start=time.monotonic();audit={};total=0
for name in ['OMAReductions','OMAStatements']:
 link=fc/name;src=Path('/dev/shm/oma-finite-generated')/name;dst=fc/(name+'.disk-backup')
 assert link.is_symlink() and link.resolve()==src
 assert dst.is_dir() and not dst.is_symlink()
 files=sorted(src.glob('*.lean'));hashes={}
 for p in files:
  data=p.read_bytes();expected=hashlib.sha256(data).hexdigest();shutil.copy2(p,dst/p.name)
  assert hashlib.sha256((dst/p.name).read_bytes()).hexdigest()==expected,p
  hashes[p.name]=expected;total+=len(data)
 audit[name]={'files':len(files),'hashes':hashes}
for name in ['OMAReductions','OMAStatements']:
 link=fc/name;dst=fc/(name+'.disk-backup')
 link.unlink();dst.rename(link)
 assert link.is_dir() and not link.is_symlink()
receipt={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'fc':str(fc),'copied_bytes':total,'wall_seconds':time.monotonic()-start,'directories':audit,'preserved':['.lake/packages','.lake/build','toolchain','original backup-only source files','tmpfs source copies']}
out=Path('/home/zlab/GitHub/oma-sprint-finite/.oma/generated-source-restoration.json');out.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='directories'}));print('Restored',[(k,v['files']) for k,v in audit.items()])
