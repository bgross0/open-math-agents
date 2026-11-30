import re,json,pathlib,collections,gzip,subprocess
HERE=pathlib.Path(__file__).resolve().parent
repo='/home/zlab/GitHub/oma-short-q23-restricted'
snapshot=json.load(open(HERE/'snapshot.json'));HEAD=snapshot['head'];BASE=snapshot['base']
regs=json.load(gzip.open(HERE/'registries.json.gz','rt'))
def git(*args):return subprocess.check_output(['git',*args],cwd=repo,text=True)
def norm(s):
 s=re.sub(r'/\-.*?\-/','',s,flags=re.S);s=re.sub(r'--[^\n]*','',s);d={}
 def sub(m):
  w=m[0]
  if len(w)>2 or w in ['by','if','in','at','of','or','as','do','to','on','lt','le','id','ℝ','ℕ','ℤ','ℚ']:return w
  if w not in d:d[w]='v'+str(len(d))
  return d[w]
 s=re.sub(r'(?<![.\w])[a-zA-Zα-ωΑ-Ω][a-zA-Z0-9α-ωΑ-Ω₀-₉]*',sub,s)
 return re.sub(r'\s+','',s)
proofs={pathlib.Path(p).stem for p in git('ls-tree','-r','--name-only',HEAD,'proofs').splitlines()}
steps={s['id']:s for v in regs.values() for s in v.get('steps',[])}
opened={i:s for i,s in steps.items() if s.get('created_at') and not any(s.get(k) for k in ['solved','blocked','refuted']) and i not in proofs}
groups={}
for i,s in opened.items():groups.setdefault(norm(s.get('statement','')),[]).append(i)
out=[];parsed=[];skipped=[]
for path in snapshot['paths']:
 if not path.startswith('proofs/'):continue
 src=pathlib.Path(path).stem;sb=''
 if re.search(r'\.H\d+$',src):
  parent,leaf=src.rsplit('.',1)
  raw=git('show',HEAD+':reductions/'+parent+'.lean');raw=re.sub(r'/\-.*?\-/','',raw,flags=re.S);raw=re.sub(r'--[^\n]*','',raw)
  m=re.search(r'^def '+leaf+r'\s*:\s*Prop\s*:=\s*(.*?)(?=^(?:def|theorem|lemma|end|private|noncomputable)\b|\Z)',raw,re.M|re.S)
  if m:sb=m[1];parsed.append(path)
  else:skipped.append(path)
 matches={i:'alpha' for i in groups.get(norm(sb),[]) if sb}
 matches.update({i:'ancestor' for i in opened if i.startswith(src+'.')})
 for id,kind in matches.items():
  if id!=src:out.append({'id':id,'source':src,'body':steps[id]['statement'],'sourcebody':sb,'match':kind,'points':steps[id].get('points')})
newsteps=[s for s in opened.values() if s.get('created_at','')>'2026-11-30T15:04:00']
json.dump(out,open(HERE/'candidates.json','w'),indent=2);json.dump(newsteps,open(HERE/'fresh-open-steps.json','w'),indent=2)
json.dump({'base':BASE,'head':HEAD,'new_proofs':sum(p.startswith('proofs/') for p in snapshot['paths']),'parsed_step_proofs':len(parsed),'skipped_step_proofs':skipped,'registered_steps':len(steps),'open_steps':len(opened),'candidate_count':len(out),'fresh_open_steps':len(newsteps)},open(HERE/'result.json','w'),indent=2)
print('candidates',len(out),'fresh open steps',len(newsteps))
for v in out:print(v['points'],v['match'],v['id'],'SOURCE',v['source'],'BODY',v['body'][:1000])
for s in newsteps:print('FRESH',s.get('points'),s['id'],s['statement'][:1800])
