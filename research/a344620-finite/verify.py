from math import isqrt
from pathlib import Path
import json

def primes_upto(n):
    s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if s[p]: s[p*p::p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]

def jacobi(a,n):
    assert n>0 and n%2
    a%=n; j=1
    while a:
        while not a%2:
            a//=2
            if n%8 in (3,5):j=-j
        a,n=n,a
        if a%4==n%4==3:j=-j
        a%=n
    return j if n==1 else 0

def main():
    ps=[p for p in primes_upto(1_000_000) if p>828]
    witnesses=[]
    for p in ps:
        a=next((a for a in range(2,isqrt(p-2)+1) if all(jacobi(v,p)==1 for v in (2*a,a*a-1,a*a+1))),None)
        if a is None: raise ValueError(f'counterexample: {p}')
        vals=(2*a,a*a-1,a*a+1)
        if not all(0<v<p and pow(v,(p-1)//2,p)==1 for v in vals):raise ValueError((p,a))
        witnesses.append((p,a))
    path=Path(__file__).with_name('witnesses.json')
    path.write_text(json.dumps(witnesses,separators=(',',':'))+'\n')
    largest=max(a for p,a in witnesses)
    print(json.dumps({'primes':len(ps),'max_parameter':largest,'examples_at_max':[p for p,a in witnesses if a==largest], 'first':witnesses[0], 'last':witnesses[-1]}))
if __name__=='__main__':main()
