#!/usr/bin/env python3
"""Approximate independent per-key Fermat reduction cost, not a kernel benchmark."""
import collections,functools,json,pathlib,time
from generate import P,cdiv,keep_f,tree,EXCLUDED
out=pathlib.Path(__file__).parent;rows=json.loads((out/'branch-frequency.json').read_text());start=time.monotonic()

def cost(r):
    seen=set()
    @functools.lru_cache(None)
    def mass(d,r):
        if not d:return cdiv(2*P,r+1)
        acc=0
        for k in range(1,5):
            if cdiv(P,r*k)<=acc:break
            q=2*r*k-1;seen.add(q)
            if keep_f(q):acc=max(acc,mass(d-1,q))
        else:acc=max(acc,cdiv(P,5*r))
        return cdiv(P+r*acc,r+1)
    value=mass(3,r);checks=0;weight2=0;weight3=0
    for q in seen:
        if q<=3 or q in EXCLUDED:continue
        for b in (2,3,5,7):
            checks+=1;weight2+=q.bit_length()**2;weight3+=q.bit_length()**3
            if q!=b and pow(b,q-1,q)!=1:break
    return value,checks,weight2,weight3

for x in rows:
    m,n,w2,w3=cost(x['r']);assert m==x['mass']
    x.update(fermat_base_checks=n,bit_square_weight=w2,bit_cube_weight=w3,cost_score=x['branches']*w2)
rows.sort(key=lambda x:(-x['cost_score'],x['r']))
(out/'estimated-cost-profile.json').write_text(json.dumps(rows,indent=2)+'\n');den=sum(x['cost_score'] for x in rows)
meta={'seconds':time.monotonic()-start,'keys':len(rows),'weighting':'distinct branches times sum of squared argument bit lengths for Fermat base checks; heuristic, not kernel measurements','coverage':[]}
for k in [190,300,512,1024]:
    es=sorted([[x['r'],x['mass']] for x in rows[:k]]);(out/f'cost-hot-{k}.json').write_text(json.dumps(es,indent=2)+'\n');(out/f'cost-hot-{k}-tree.txt').write_text(tree(es)+'\n')
    meta['coverage'].append({'k':k,'estimated_cost_fraction':sum(x['cost_score'] for x in rows[:k])/den})
(out/'estimated-cost-metadata.json').write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps(meta,indent=2))
