import json,pathlib,subprocess,re,concurrent.futures,gzip,datetime
out=pathlib.Path('/home/zlab/GitHub/oma-short-lemmas/research/final-broad-scan-20261130-1445')
paths=pathlib.Path('/tmp/short-final-broad-paths.txt').read_text().splitlines();roots=sorted(set(re.split(r'\.R\d+(?:\.|$)',pathlib.Path(p).stem)[0] for p in paths))
def get(r):
 try:
  p=subprocess.run(['curl','-sSL','--max-time','35','https://lefttosolve.com/api/problems/'+r],text=True,capture_output=True)
  return r,json.loads(p.stdout)
 except Exception as e:return r,{'fetch_error':str(e)}
a=dict(concurrent.futures.ThreadPoolExecutor(4).map(get,roots))
with gzip.open(out/'registries.json.gz','wt') as f:json.dump(a,f)
(out/'snapshot.json').write_text(json.dumps({'base':'45ee2f109689700be306d5f852cad6aa63e5a884','head':'e09afd7f5ac5cf12806db302e6d5869f4ff29ac8','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'paths':paths,'roots':roots},indent=2)+'\n')
print('roots',len(a),'steps',sum(len(v.get('steps',[])) for v in a.values()),'errors',[(r,v.get('error',v.get('fetch_error'))) for r,v in a.items() if v.get('error') or v.get('fetch_error')])
