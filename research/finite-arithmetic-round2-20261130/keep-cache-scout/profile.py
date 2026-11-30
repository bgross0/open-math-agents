#!/usr/bin/env python3
"""Untrusted bounded fallback keepLit query profile; no Lean theorem claim."""
import collections,hashlib,json,pathlib,sys,time
HERE=pathlib.Path(__file__).resolve().parent
BASE=HERE.parent/'path-mass-cache';sys.path.insert(0,str(BASE))
limit=int(sys.argv[3]) if len(sys.argv)>3 else 1168
counts=collections.Counter();cold=collections.Counter();seen=set()
def record_keep(m,D,N):
 w=2*m;ratio=(D+1)//w;w*=2**max(ratio.bit_length()-1,0)
 while w<=N+1:
  if w>D+1:
   q=w-1;counts[q]+=1
   if q not in seen:cold[q]+=1;seen.add(q)
  w*=2
code=(BASE/'query_profile.py').read_text().split('limit=int(sys.argv[3])',1)[0]
code=code.replace('   row_calls[m]+=1;', '   if m not in rows:record_keep(m,D,N)\n   row_calls[m]+=1;')
exec(compile(code,str(BASE/'query_profile.py'),'exec'),globals())
t0=time.monotonic();done=0
for idx,st,ch in branches[:limit]:
 seen.clear();assert run(st,{branches[k][1] for k in ch})!=0;done+=1
 if time.monotonic()-t0>55:break
ranked=sorted(cold,key=lambda q:(-cold[q],q));total=sum(cold.values());raw=sum(counts.values());result=[]
for n in [128,512,1024,2048,4096]:
 ks=ranked[:n];entries=[[q,bool(keep_f(q))] for q in ks]
 (out/f'cache-{n}.json').write_text(json.dumps(entries,separators=(',',':'))+'\n')
 result.append({'entries':len(ks),'distinct_branch_coverage':sum(cold[q] for q in ks)/total,'raw_coverage':sum(counts[q] for q in ks)/raw,'true_entries':sum(v for q,v in entries),'json_bytes':(out/f'cache-{n}.json').stat().st_size})
meta={'source_sha256':hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest(),'branches':done,'seconds':time.monotonic()-t0,'distinct_keys':len(cold),'distinct_branch_keys':total,'raw_queries':raw,'cache_choices':result,'limitation':'Independent Python replay and guessed cross-call sharing are not Lean kernel timings. Counts cover only uncached successor-generation keepLit calls, not pathMassF internal keepF calls.'}
(out/'profile.json').write_text(json.dumps(meta,indent=2)+'\n');(out/'frequencies.json').write_text(json.dumps([[q,cold[q],counts[q]] for q in ranked])+'\n');print(json.dumps(meta,indent=2))
