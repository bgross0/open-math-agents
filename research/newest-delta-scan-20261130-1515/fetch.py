import json,pathlib,subprocess,re,concurrent.futures,gzip,datetime
out=pathlib.Path('/home/zlab/GitHub/oma-short-lemmas/research/newest-delta-scan-20261130-1515')
paths=pathlib.Path('/tmp/short-delta1515-paths.txt').read_text().splitlines();roots=sorted(set(re.split(r'\.R\d+(?:\.|$)',pathlib.Path(p).stem)[0] for p in paths))
def get(r):
 try:
  p=subprocess.run(['curl','-sSL','--max-time','35','https://lefttosolve.com/api/problems/'+r],text=True,capture_output=True)
  return r,json.loads(p.stdout)
 except Exception as e:return r,{'fetch_error':str(e)}
a=dict(concurrent.futures.ThreadPoolExecutor(4).map(get,roots))
with gzip.open(out/'registries.json.gz','wt') as f:json.dump(a,f)
(out/'snapshot.json').write_text(json.dumps({'base':'d4911f201458e3747c624b895ac3ddd317fad77a','head':'39cb638e400deb5cd1658c6d46593f67c3736570','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'paths':paths,'roots':roots},indent=2)+'\n')
print('roots',len(a),'steps',sum(len(v.get('steps',[])) for v in a.values()),'errors',[(r,v.get('error',v.get('fetch_error'))) for r,v in a.items() if v.get('error') or v.get('fetch_error')])
