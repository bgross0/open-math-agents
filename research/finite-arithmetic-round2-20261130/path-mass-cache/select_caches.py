#!/usr/bin/env python3
"""Select bounded-size cache variants from query_profile.py output."""
import gzip,json,pathlib
from generate import tree
out=pathlib.Path(__file__).parent

def read(name):
    p=out/name
    return json.loads(p.read_text() if p.exists() else gzip.decompress((out/(name+'.gz')).read_bytes()))

def rowtree(es):
    if not es:return 'z'
    mid=len(es)//2;x=es[mid]
    return f'(t {x["m"]} ['+', '.join(map(str,x['values']))+'] '+rowtree(es[:mid])+' '+rowtree(es[mid+1:])+')'

for source,prefix,countkey in [('query-profile.json','hot','calls'),('branch-frequency.json','branch-hot','branches')]:
    a=read(source);meta=[];den=sum(x[countkey] for x in a)
    for k in [32,64,96,128,190,300,512,1024]:
        es=sorted([[x['r'],x['mass']] for x in a[:k]])
        (out/f'{prefix}-{k}.json').write_text(json.dumps(es,indent=2)+'\n');(out/f'{prefix}-{k}-tree.txt').write_text(tree(es)+'\n')
        meta.append({'entries':k,'bytes':(out/f'{prefix}-{k}-tree.txt').stat().st_size,'coverage':sum(x[countkey] for x in a[:k])/den,'denominator':countkey})
    (out/f'{prefix}-selection.json').write_text(json.dumps(meta,indent=2)+'\n')
a=[x for x in read('row-query-profile.json') if not x['already_cached']];den=sum(x['branches'] for x in a);meta=[]
for k in [32,64,128,256]:
    es=sorted(a[:k],key=lambda x:x['m']);(out/f'row-hot-{k}.json').write_text(json.dumps(es,indent=2)+'\n');(out/f'row-hot-{k}-tree.txt').write_text(rowtree(es)+'\n')
    meta.append({'k':k,'tree_bytes':(out/f'row-hot-{k}-tree.txt').stat().st_size,'distinct_branch_coverage_of_fallback':sum(x['branches'] for x in a[:k])/den,'entries':sum(len(x['values']) for x in es)})
(out/'row-hot-coverage.json').write_text(json.dumps({'uncached_keys':len(a),'fallback_distinct_branch_pairs':den,'tables':meta},indent=2)+'\n')
