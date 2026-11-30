#!/usr/bin/env python3
"""Untrusted Python replay of branch checks for profiling; not proof validation."""
import ast,collections,functools,json,pathlib,re,sys,time
from generate import P,cdiv,keep_f,path_mass_f,tree
src=pathlib.Path(sys.argv[1]).read_text();out=pathlib.Path(sys.argv[2]);start=time.monotonic()
rows={int(k):list(map(int,re.findall(r'\d+',v))) for k,v in re.findall(r'\(t (\d+) \[([^\]]*)\]',src[src.index('private def rows751'):src.index('/-- Every cached entry is checked against the original primality predicate. -/')])}
tab=ast.literal_eval(src.split('def tab_11_7_66 : List (List (Nat × Nat) × Nat) :=',1)[1].split('theorem tab_11_7_66_ok',1)[0].strip())
weights={k:(int(a),int(b)) for k,a,b in re.findall(r'def (w\d+) : Nat × Nat := \((\d+), (\d+)\)',src)};weights['(1, 1)']=(1,1)
branches=[]
for idx,w,num,den,tops,spent,children in re.findall(r'def branch(\d+) : Branch :=\s*prove \(state (w\d+|\(1, 1\)) (\d+) (\d+) \[([\d, ]*)\] (\d+)\) \[([^\]]*)\]',src):
 ts=tuple(map(int,re.findall(r'\d+',tops)));a,b=weights[w]
 branches.append((int(idx),(a*int(num),b*int(den),ts,ts[0] if ts else 3,int(spent)),list(map(int,re.findall(r'branch(\d+)',children)))))
assert [x[0] for x in branches]==list(range(1168))
B=2**66;TN=3**7;TD=2**11;LN=TN*B;LD=TD*(B+1)
row_calls=collections.Counter();row_branches=collections.Counter();row_branch_keys=set();queries=collections.Counter();branch_frequency=collections.Counter();first50=collections.Counter();branch_keys=set();branch_calls=[];visited=0;miss_rows=set()
@functools.lru_cache(None)
def leaf(sp,n):
 if sp>=len(tab):return 0
 ents,last=tab[sp]
 for a,b in ents:
  if a>n:return b
 return last

def force(num,den,t,sp,n):
 z=leaf(sp,n)
 return 2*t<n and z<P and num*n*P*LD < den*LN*(n-2*t)*(P-z)

def masscut(num,den,m):return m<P and num*P*LD < den*LN*(P-m)

def rawrow(m):
 miss_rows.add(m);w=2*m;qs=[]
 for _ in range(66):
  if w>B:break
  if keep_f(w-1):qs.append(w-1)
  w*=2
 return qs

@functools.lru_cache(None)
def row(m):return rows[m] if m in rows else rawrow(m)

def successors(tops,D,N,b):
 cs=[]
 def emit(m,g):
  for e in range(b):
   if 2*m>N+1:break
   row_calls[m]+=1;row_branch_keys.add(m)
   for q in row(m):
    if q>N:break
    if q>D:cs.insert(0,(q,g,e))
   m*=3
 def subs(ts,m,g):
  if not ts:return
  t,*rest=ts
  if 2*m*t<=N+1:
   emit(m*t,(t,)+g);subs(rest,m*t,(t,)+g)
  subs(rest,m,g)
 emit(1,());subs(list(tops),1,())
 return sorted(cs,key=lambda c:c[0])

def run(st,fr,f=96):
 global visited
 visited+=1
 if not f:return 0
 num,den,tops,H,sp=st
 if st in fr or TN*den<=num*TD:return 1
 if LN*den<=num*LD:return 0
 D=max(H,(num*TD)//(TN*den-num*TD));t=len(tops);E=max(D,2*t+1)
 for _ in range(128):
  if B<=E:return 0
  if force(num,den,t,sp,E):break
  E*=2
 else:return 0
 PE=min(B-1,8*E);cs=successors(tops,D,PE,max(6-sp,0));parents={t:[q for q,g,e in cs if g and max(g)==t] for t in tops}
 def cut(n):
  mass=leaf(sp,n)
  for rs in parents.values():
   best=cdiv(2*P,PE+2)
   for r in rs:
    if r<=n:continue
    if cdiv(2*P,r+1)<=best:break
    queries[r]+=1;branch_keys.add(r);best=max(best,path_mass_f(P,4,3,r))
   mass+=best
  return masscut(num,den,mass) or force(num,den,t,sp,n)
 acc=1
 for q,g,e in cs:
  if q>E or cut(q-1):return acc
  newtops=(q,)+tuple(t for t in tops if t not in g)
  n=run((num*(q+1),den*q,newtops,q,sp+e),fr,f-1)
  if not n:return 0
  acc+=n
 return acc

limit=int(sys.argv[3]) if len(sys.argv)>3 else len(branches)
for idx,st,ch in branches[:limit]:
 branch_keys.clear();row_branch_keys.clear();before=sum(queries.values());res=run(st,{branches[k][1] for k in ch});branch_frequency.update(branch_keys);row_branches.update(row_branch_keys);branch_calls.append({'branch':idx,'result':res,'pm_calls':sum(queries.values())-before,'distinct_pm_keys':len(branch_keys)})
 if idx==49:first50=queries.copy()
 if not res:raise RuntimeError(f'Python replay failed branch {idx}')
 if idx%100==0:print(idx,len(queries),sum(queries.values()),time.monotonic()-start,flush=True)
 if time.monotonic()-start>60:break
rank=sorted(queries.items(),key=lambda z:(-z[1],z[0]));results=[{'r':r,'calls':c,'mass':path_mass_f(P,4,3,r)} for r,c in rank]
(out/'query-profile.json').write_text(json.dumps(results,indent=2)+'\n');(out/'branch-profile.json').write_text(json.dumps(branch_calls,indent=2)+'\n')
for k in [32,64,96,128,190,300]:
 entries=sorted((r,path_mass_f(P,4,3,r)) for r,_ in rank[:k]);(out/f'hot-{k}-tree.txt').write_text(tree(entries)+'\n')
rowrank=sorted(row_branches.items(),key=lambda z:(-z[1],z[0]))
(out/'row-query-profile.json').write_text(json.dumps([{'m':m,'branches':c,'calls':row_calls[m],'already_cached':m in rows,'values':row(m)} for m,c in rowrank],indent=2)+'\n')
coldrank=sorted(branch_frequency.items(),key=lambda z:(-z[1],z[0]))
(out/'branch-frequency.json').write_text(json.dumps([{'r':r,'branches':c,'calls':queries[r],'mass':path_mass_f(P,4,3,r)} for r,c in coldrank],indent=2)+'\n')
for k in [190,300]:
 entries=sorted((r,path_mass_f(P,4,3,r)) for r,_ in coldrank[:k]);(out/f'branch-hot-{k}-tree.txt').write_text(tree(entries)+'\n')
meta={'branches_replayed':len(branch_calls),'visited_nodes':visited,'query_count':sum(queries.values()),'distinct_keys':len(queries),'under_1m_queries':sum(c for r,c in queries.items() if r<=10**6),'missing_row_key_count':len(miss_rows),'branch_distinct_total':sum(branch_frequency.values()),'branch_hot_coverages':{str(k):sum(c for r,c in coldrank[:k])/sum(branch_frequency.values()) for k in [32,64,96,128,190,300]},'first50_hot190_coverage':sum(first50[r] for r,c in rank[:190])/sum(first50.values()),'seconds':time.monotonic()-start,'hot_coverages':{str(k):sum(c for r,c in rank[:k])/sum(queries.values()) for k in [32,64,96,128,190]},'warning':'Untrusted Python replay used only for profiling. Kernel remains sole certificate authority.'}
(out/'query-profile-metadata.json').write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps(meta,indent=2))
