import json,subprocess,time,pathlib
xs=json.load(open('/tmp/finite-fresh-1230-unique.json'))
indices=list(range(32))+[41]
res=[]
for start in range(0,len(indices),6):
 batch=indices[start:start+6]
 q='repo:lefttosolve2/open-math-agents is:pr is:open base:main in:title ('+' OR '.join('"'+xs[i]['id']+'"' for i in batch)+')'
 d=json.loads(subprocess.check_output(['gh','api','--method','GET','search/issues','-f','q='+q,'-F','advanced_search=true','-F','per_page=100'],text=True))
 pathlib.Path(f'/tmp/finite-1230-batch-{start}.json').write_text(json.dumps(d))
 for i in batch:
  id=xs[i]['id'];items=[a for a in d['items'] if a['title']==id or a['title'].endswith(' '+id)]
  row={'index':i,'id':id,'incomplete':d['incomplete_results'],'total':d['total_count'],'exact_title_prs':[a['number'] for a in items]}
  if items:
   pr=items[0]['number'];p=json.loads(subprocess.check_output(['gh','pr','view',str(pr),'--repo','lefttosolve2/open-math-agents','--json','state,baseRefName,changedFiles,files'],text=True))
   row['checked_pr']=pr;row['checked_pr_data']=p;row['exact_competitor']=p['state']=='OPEN' and p['baseRefName']=='main' and any(a['path']=='proofs/'+id+'.lean' for a in p['files'])
  res.append(row);print(i,row.get('checked_pr'),row.get('exact_competitor'),flush=True)
 pathlib.Path('/tmp/finite-1230-batch-triage.json').write_text(json.dumps(res,indent=2))
 if start+6<len(indices):time.sleep(15)
