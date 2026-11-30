#!/usr/bin/env python3
"""Untrusted candidate cache data; every entry must be kernel checked by Lean.
Faithful to FastSharp.keepF/pathMassF/scanF, including the Fermat predicate.
"""
import argparse, collections, functools, hashlib, json, pathlib, re, time

P = 2**106
EXCLUDED = {7,17,67,83,331,661}
COUNTS = collections.Counter()

def cdiv(a,b):
    # Lean Nat subtraction and division (including division by zero).
    return max(a+b-1,0)//b if b else 0

@functools.lru_cache(None)
def keep_f(r):
    COUNTS['unique_keep_calls'] += 1
    if r <= 3 or r in EXCLUDED:
        return False
    for b in (2,3,5,7):
        COUNTS['fermat_base_checks'] += 1
        if r != b and pow(b,r-1,r) != 1:
            return False
    return True

@functools.lru_cache(None)
def path_mass_f(P,L,d,r):
    COUNTS['unique_path_calls'] += 1
    if d == 0:
        return cdiv(2*P,r+1)
    return cdiv(P+r*scan_f(P,L,r,lambda q:path_mass_f(P,L,d-1,q),L,0),r+1)

def scan_f(P,L,r,f,n,acc):
    # Nat.rec is evaluated from argument n down to zero, with predecessor n-1.
    while n:
        n -= 1
        k=max(L-n,0)
        if cdiv(P,r*k) <= acc:
            COUNTS['scan_early_stop'] += 1
            return acc
        q=max(2*r*k-1,0)
        if keep_f(q):
            acc=max(acc,f(q))
    return max(acc,cdiv(P,(L+1)*r))

def tree(entries):
    if not entries:return 'z'
    mid=len(entries)//2;r,m=entries[mid]
    return f'(t {r} [{m}] {tree(entries[:mid])} {tree(entries[mid+1:])})'

def main():
    ap=argparse.ArgumentParser();ap.add_argument('source',type=pathlib.Path);ap.add_argument('--output',type=pathlib.Path,default=pathlib.Path('.'));args=ap.parse_args()
    source=args.source.read_text();start=time.monotonic()
    row_block=source[source.index('private def rows751'):source.index('/-- Every cached entry is checked against the original primality predicate. -/')]
    rows={int(k):[int(v) for v in re.findall(r'\d+',xs)] for k,xs in re.findall(r'\(t (\d+) \[([^\]]*)\]',row_block)}
    candidates=sorted(set(q for xs in rows.values() for q in xs))
    top_frequency=collections.Counter()
    for xs in re.findall(r'prove \(state .*? \[([\d, ]*)\] \d+\)',source):
        top_frequency.update(map(int,re.findall(r'\d+',xs)))
    pairs=[[r,path_mass_f(P,4,3,r)] for r in candidates]
    low=[e for e in pairs if e[0]<=1_000_000]
    args.output.mkdir(parents=True,exist_ok=True)
    for name,entries in [('all',pairs),('under-1m',low)]:
        (args.output/f'{name}.json').write_text(json.dumps(entries,indent=2)+'\n')
        (args.output/f'{name}-tree.txt').write_text(tree(entries)+'\n')
    ranked=sorted(pairs,key=lambda e:(-top_frequency[e[0]],e[0]))
    (args.output/'top-frequency.json').write_text(json.dumps([{'r':r,'mass':m,'branch_top_occurrences':top_frequency[r]} for r,m in ranked],indent=2)+'\n')
    meta={'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'P':P,'L':4,'depth':3,'row_count':len(rows),'candidate_count':len(candidates),'under_1m_count':len(low),'branch_top_distinct':len(top_frequency),'seconds':time.monotonic()-start,'counts':dict(COUNTS),'warning':'Untrusted Python-generated data. Must be verified against original pmLit by Lean kernel before use. Top occurrences are only a proxy, not measured pmLit query frequencies.'}
    (args.output/'generation.json').write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps(meta,indent=2))
if __name__=='__main__':main()
