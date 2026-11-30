import json,subprocess,pathlib,time
p=pathlib.Path(__file__).resolve().parent
src=pathlib.Path('/home/zlab/GitHub/oma-short-lemmas/research/final-delta-scan-20261130-1505/candidates.json')
cs=json.loads(src.read_text())[16:33]
(p/'candidates.json').write_text(json.dumps(cs,indent=2)+'\n')
out=[]
for start in range(0,len(cs),3):
 if start:time.sleep(15)
 batch=[c['id'] for c in cs[start:start+3]]
 q='repo:lefttosolve2/open-math-agents is:pr is:open ('+' OR '.join('"'+i+'"' for i in batch)+')'
 cp=subprocess.run(['gh','api','search/issues','--method','GET','-f','q='+q,'-f','per_page=100'],text=True,capture_output=True)
 r=json.loads(cp.stdout) if cp.returncode==0 else {'error':cp.stderr}
 out.append({'ids':batch,'response':r});(p/'pending.json').write_text(json.dumps(out,indent=2)+'\n')
 print('BATCH',start,'count',r.get('total_count'),'incomplete',r.get('incomplete_results'),flush=True)
 for c in batch:
  hits=[v for v in r.get('items',[]) if v['title'].strip()==c]
  print(c,[(v['number'],v['title']) for v in hits],flush=True)
