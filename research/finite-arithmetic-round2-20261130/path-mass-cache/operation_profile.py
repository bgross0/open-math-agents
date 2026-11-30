#!/usr/bin/env python3
"""Structural operation counts; Python timings are NOT Lean-kernel timings.
Uses the same independent replay definitions as query_profile.py, instrumented
without changing the search's returned values. No Lean/source files are edited.
"""
import bisect,collections,cProfile,hashlib,json,pathlib,pstats,sys,time
HERE=pathlib.Path(__file__).parent
SOURCE=pathlib.Path(sys.argv[1]);OUTPUT=pathlib.Path(sys.argv[2]);LIMIT=int(sys.argv[3]) if len(sys.argv)>3 else 50
OUTPUT.mkdir(parents=True,exist_ok=True)
DO_PROFILE=len(sys.argv)<5 or sys.argv[4]!="no-profile"
leaf_branch_keys=set();fallback_keep_branch_keys=set()
OPS=collections.Counter();SIZES=collections.Counter();SORT_BY_SIZE=collections.defaultdict(lambda:[0,0,0]);TIMES=collections.Counter()

def merge_count(xs):
 if len(xs)<2:return xs,0
 m=len(xs)//2;left,lc=merge_count(xs[:m]);right,rc=merge_count(xs[m:]);i=j=0;out=[];count=lc+rc
 while i<len(left) and j<len(right):
  count+=1
  if left[i][0]<=right[j][0]:out.append(left[i]);i+=1
  else:out.append(right[j]);j+=1
 return out+left[i:]+right[j:],count

def profile_sort(cs):
 # FastSharp.sortCands folds right, inserting x before the first y with x<=y.
 # bisect_left gives the exact number of preceding false comparisons; add the
 # terminating true comparison unless insertion reaches the end of the list.
 st=time.monotonic();keys=[];ins=0
 for q,g,e in reversed(cs):
  j=bisect.bisect_left(keys,q);ins+=j+(j<len(keys));keys.insert(j,q)
 sorted_cs=sorted(cs,key=lambda c:c[0]);merged,mc=merge_count(cs)
 assert sorted_cs==merged
 n=len(cs);SIZES[n]+=1;OPS['sort_calls']+=1;OPS['insertion_comparisons']+=ins;OPS['merge_comparisons']+=mc;OPS['candidates_sorted']+=n
 z=SORT_BY_SIZE[n];z[0]+=1;z[1]+=ins;z[2]+=mc
 TIMES['sort_instrumentation_seconds']+=time.monotonic()-st
 return sorted_cs

def profile_fallback(m,D,N):
 w=2*m;ratio=(D+1)//w;w*=2**max(ratio.bit_length()-1,0)
 while w<=N+1:
  OPS['fallback_doubling_steps']+=1
  if w>D+1:
   q=w-1;OPS['fallback_keep_queries']+=1
   if q not in fallback_keep_branch_keys:
    fallback_keep_branch_keys.add(q);OPS['fallback_keep_distinct_branch_keys']+=1
  w*=2

# Load definitions only, then run a bounded selection ourselves. This shares
# one maintained parser/replay instead of forking the mathematical algorithm.
code=(HERE/'query_profile.py').read_text().split('limit=int(sys.argv[3])',1)[0]
code=code.replace('return sorted(cs,key=lambda c:c[0])','return profile_sort(cs)')
code=code.replace('def successors(tops,D,N,b):\n cs=[]','def successors(tops,D,N,b):\n OPS["successor_calls"]+=1\n cs=[]')
code=code.replace(' def emit(m,g):\n  for e', ' def emit(m,g):\n  OPS["emit_calls"]+=1\n  for e')
code=code.replace('   row_calls[m]+=1;', '   OPS["row_uses"]+=1;OPS["cached_row_uses" if m in rows else "fallback_row_uses"]+=1\n   row_calls[m]+=1;')
code=code.replace('   row_calls[m]+=1;', '   if m not in rows:profile_fallback(m,D,N)\n   row_calls[m]+=1;')
code=code.replace('   for q in row(m):\n    if q>N', '   for q in row(m):\n    OPS["row_entries_visited"]+=1\n    if q>N')
code=code.replace('if q>D:cs.insert(0,(q,g,e))', 'if q>D:cs.insert(0,(q,g,e));OPS["candidates_emitted"]+=1')
code=code.replace(' def subs(ts,m,g):\n  if not ts', ' def subs(ts,m,g):\n  OPS["subset_recursion_calls"]+=1\n  if not ts')
code=code.replace(' D=max(H,', ' OPS["node_divisions"]+=1;OPS["max_weight_bits"]=max(OPS["max_weight_bits"],num.bit_length(),den.bit_length())\n D=max(H,')
code=code.replace('for _ in range(128):\n  if B<=E', 'for _ in range(128):\n  OPS["find_end_iterations"]+=1\n  if B<=E')
code=code.replace(';parents={t:', ';OPS["parent_candidates_if_shared"]+=len(cs)*len(tops);parents={t:')
code=code.replace(' def cut(n):\n  mass=', ' def cut(n):\n  OPS["cut_calls"]+=1;OPS["parent_candidates_if_unshared"]+=len(cs)*len(tops)\n  mass=')
code=code.replace('  for rs in parents.values():\n   best=', '  for rs in parents.values():\n   OPS["best_at_calls"]+=1\n   best=')
code=code.replace('   for r in rs:\n    if r<=n', '   for r in rs:\n    OPS["best_at_list_entries"]+=1\n    if r<=n')
code=code.replace('queries[r]+=1;', 'OPS["pm_calls"]+=1;queries[r]+=1;')
code=code.replace(' for q,g,e in cs:\n  if q>E', ' for q,g,e in cs:\n  OPS["search_loop_entries"]+=1\n  if q>E')
exec(compile(code,str(HERE/'query_profile.py'),'exec'),globals())
_original_force=force;_original_masscut=masscut;_original_cdiv=cdiv;_original_leaf=leaf
leafkeys=[[a for a,b in ents] for ents,last in tab]

def leaf(sp,n):
 OPS['leaf_calls']+=1
 ks=leafkeys[sp] if sp<len(leafkeys) else []
 i=bisect.bisect_right(ks,n);linear=i+(i<len(ks));lo=0;hi=len(ks);binary=0
 while lo<hi:
  binary+=1;mid=(lo+hi)//2
  if ks[mid]<=n:lo=mid+1
  else:hi=mid
 OPS['leaf_linear_comparisons_raw']+=linear;OPS['leaf_binary_comparisons_raw']+=binary
 if (sp,n) not in leaf_branch_keys:
  leaf_branch_keys.add((sp,n));OPS['leaf_distinct_branch_keys']+=1;OPS['leaf_linear_comparisons_cold']+=linear;OPS['leaf_binary_comparisons_cold']+=binary
 return _original_leaf(sp,n)

def force(num,den,t,sp,n):
 OPS['force_calls']+=1
 if not 2*t<n:return False
 z=leaf(sp,n)
 if not z<P:return False
 OPS['force_big_product_comparisons']+=1
 return num*n*P*LD < den*LN*(n-2*t)*(P-z)

def masscut(num,den,m):
 OPS['mass_cut_calls']+=1
 if m<P:OPS['mass_big_product_comparisons']+=1
 return _original_masscut(num,den,m)

def cdiv(a,b):
 OPS['direct_ceiling_divisions']+=1
 return _original_cdiv(a,b)

prof=cProfile.Profile();start=time.monotonic();results=[]
if DO_PROFILE:prof.enable()
for idx,st,ch in branches[:LIMIT]:
 leaf_branch_keys.clear();fallback_keep_branch_keys.clear()
 r=run(st,{branches[k][1] for k in ch});assert r!=0
 results.append({'branch':idx,'result':r})
 if time.monotonic()-start>55:break
if DO_PROFILE:prof.disable()
elapsed=time.monotonic()-start
if DO_PROFILE:prof.dump_stats(str(OUTPUT/'python.cprofile'))
if DO_PROFILE:
 with (OUTPUT/'python-profile.txt').open('w') as f:
  pstats.Stats(prof,stream=f).strip_dirs().sort_stats('cumulative').print_stats(35)
meta={'source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'requested_branches':LIMIT,'branches_completed':len(results),'seconds':elapsed,'visited_nodes':visited,'operations':dict(OPS),'candidate_length_histogram':dict(sorted(SIZES.items())),'max_candidates':max(SIZES,default=0),'instrumentation_timings':dict(TIMES),'warning':'Python caches, optimized data structures and cProfile overhead differ from Lean. Exact insertion comparisons are structural counts for the replayed candidate lists; merge comparisons use a conventional stable contiguous-halves merge, not necessarily the chosen Lean implementation.'}
(OUTPUT/'operations.json').write_text(json.dumps(meta,indent=2)+'\n');(OUTPUT/'sort-by-size.json').write_text(json.dumps({n:{'lists':v[0],'insertion':v[1],'merge':v[2]} for n,v in sorted(SORT_BY_SIZE.items())},indent=2)+'\n')
print(json.dumps({k:v for k,v in meta.items() if k not in ['candidate_length_histogram','warning']},indent=2))
