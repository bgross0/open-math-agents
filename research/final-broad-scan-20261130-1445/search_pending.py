import json,subprocess,pathlib,time
p=pathlib.Path('/home/zlab/GitHub/oma-short-lemmas/research/final-broad-scan-20261130-1445')
cs=json.load(open(p/'candidates.json'));ss=json.load(open(p/'fresh-open-steps.json'))
ids=[s['id'] for s in ss if '∀ (T B : Finset ℕ)' in s['statement'] or '(d = s ∨ d = 2*s' in s['statement']]
ids +=[c['id'] for c in cs if c['match']=='ancestor']+[c['id'] for c in cs if c['match']=='alpha'][1:]
out=[]
for start in range(0,len(ids),3):
 if start:time.sleep(15)
 batch=ids[start:start+3];q='repo:lefttosolve2/open-math-agents is:pr is:open ('+' OR '.join('"'+i+'"' for i in batch)+')'
 cp=subprocess.run(['gh','api','search/issues','--method','GET','-f','q='+q,'-f','per_page=100'],text=True,capture_output=True)
 if cp.returncode: print('ERROR',cp.stderr,flush=True);r={'error':cp.stdout}
 else:r=json.loads(cp.stdout)
 out.append({'ids':batch,'response':r});json.dump(out,open(p/'pending-search2.json','w'),indent=2)
 print('BATCH',batch,'COUNT',r.get('total_count'),'INCOMPLETE',r.get('incomplete_results'),flush=True)
 for v in r.get('items',[]):print(v['number'],v['title'],flush=True)
