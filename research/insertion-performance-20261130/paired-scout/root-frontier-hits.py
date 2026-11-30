from pathlib import Path
import sys,time,json
repo=Path('/home/zlab/GitHub/oma-fixed-support')
profile=repo/'research/finite-arithmetic-round2-20261130/path-mass-cache'
sys.path.insert(0,str(profile))
sys.argv=['query_profile.py',str(repo/'research/number-theory-sprint-20261130/q31-pruned/solution.lean'),'/tmp']
s=(profile/'query_profile.py').read_text().split('\nlimit=int',1)[0]
s=s.replace('if st in fr or TN*den<=num*TD:return 1','if st in fr:\n  hits.add(st);return 1\n if TN*den<=num*TD:return 1')
exec(s,globals())
used={};removed=[]
for idx,st,ch in branches:
 hits=set();res=run(st,{branches[k][1] for k in ch})
 assert res,(idx,res)
 used[idx]=[k for k in ch if branches[k][1] in hits]
 removed.extend((idx,k) for k in ch if k not in used[idx])
 if time.monotonic()-start>75:raise RuntimeError('bounded diagnostic timeout')
def closure(ns,g):
 out=set()
 def visit(n):
  if n in out:return
  out.add(n)
  for k in g[n]:visit(k)
 for n in ns:visit(n)
 return sorted(out)
g={i:ch for i,st,ch in branches}
result={'elapsed_seconds':time.monotonic()-start,'removed_edges':removed,'original_all':len(closure([1167],g)),'actual_all':len(closure([1167],used)),'original_paired':len(closure([892,893],g)),'actual_paired':len(closure([892,893],used)),'original_single':len(closure([899,1164,1165],g)),'actual_single':len(closure([899,1164,1165],used)),'warning':'Untrusted Python replay; any modified Lean proof still requires full official verification.'}
Path('/tmp/root-frontier-hits.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
