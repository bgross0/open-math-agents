import re,json,pathlib,collections,gzip
HERE=pathlib.Path(__file__).resolve().parent
def norm(s):
 s=re.sub(r'/\-.*?\-/','',s,flags=re.S);s=re.sub(r'--[^\n]*','',s)
 d={}
 def sub(m):
  w=m[0]
  if len(w)>2 or w in ['by','if','in','at','of','or','as','do','to','on','lt','le','id','ℝ','ℕ','ℤ','ℚ']:return w
  if w not in d:d[w]='v'+str(len(d))
  return d[w]
 s=re.sub(r'(?<![.\w])[a-zA-Zα-ωΑ-Ω][a-zA-Z0-9α-ωΑ-Ω₀-₉]*',sub,s)
 return re.sub(r'\s+','',s)
steps={s['id']:s for s in json.load(gzip.open(HERE/'registry.json.gz','rt'))['steps']}
import subprocess
repo='/home/zlab/GitHub/oma-short-q23-restricted'
BASE='b31ec0b3b3600d5728b87acffc1b4b5fa504b7d4'
HEAD=json.load(open(HERE/'snapshot.json'))['head']
def git(*args):return subprocess.check_output(['git',*args],cwd=repo,text=True)
proofs={pathlib.Path(p).stem for p in git('ls-tree','-r','--name-only',HEAD,'proofs').splitlines()}
paths=git('diff','--name-only',BASE,HEAD,'--','proofs/Erdos1052*').splitlines()
out=[]
parsed=[]
skipped=[]
opensteps={i:s for i,s in steps.items() if s.get('created_at') and not any(s.get(k) for k in ['solved','blocked','refuted']) and i not in proofs}
groups={}
for i,s in opensteps.items():groups.setdefault(norm(s['statement']),[]).append(i)
for path in paths:
 src=pathlib.Path(path).stem
 if not re.search(r'\.H\d+$',src):
  skipped.append({'path':path,'reason':'not a step proof'});continue
 parent,leaf=src.rsplit('.',1)
 raw=git('show',HEAD+':reductions/'+parent+'.lean')
 raw=re.sub(r'/\-.*?\-/','',raw,flags=re.S);raw=re.sub(r'--[^\n]*','',raw)
 m=re.search(r'^def '+leaf+r'\s*:\s*Prop\s*:=\s*(.*?)(?=^(?:def|theorem|lemma|end|private|noncomputable)\b|\Z)',raw,re.M|re.S)
 if not m:
  skipped.append({'path':path,'reason':'statement extraction failed'});continue
 parsed.append(path)
 sb=m[1]
 matches={i:'alpha' for i in groups.get(norm(sb),[])}
 matches.update({i:'ancestor' for i in opensteps if i.startswith(src+'.')})
 for id,kind in matches.items():
  if id!=src:out.append({'id':id,'source':src,'body':steps[id]['statement'],'sourcebody':sb,'match':kind})
json.dump(out,open(HERE/'candidates.json','w'),indent=2)
print('Fresh proofs',len(paths),'candidates',len(out))
for v in out:print(v['match'],v['id'],v['source'])

json.dump({'base':BASE,'head':HEAD,'new_proof_paths':paths,'parsed_proofs':parsed,'skipped':skipped,'registry_steps':len(steps),'registered_open_steps_without_merged_proof':len(opensteps),'candidate_count':len(out)},open(HERE/'result.json','w'),indent=2)
