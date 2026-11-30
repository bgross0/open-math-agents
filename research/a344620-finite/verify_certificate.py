"""Independent exact checker: trial division and Euler criterion only."""
import json
from math import isqrt
from pathlib import Path

def prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    return all(n % d for d in range(3, isqrt(n)+1, 2))

small_primes = [n for n in range(3,1001,2) if prime(n)]

def prime_in_range(n):
    return n % 2 != 0 and all(n % p for p in small_primes if p*p <= n)

rows = json.loads(Path(__file__).with_name('witnesses.json').read_text())
expected = (p for p in range(829,1_000_001,2) if prime_in_range(p))
count=0
for p,a in rows:
    if next(expected, None) != p: raise ValueError(('missing, duplicate or composite entry',p))
    if not (2 <= a <= 78 and a*a+1 < p): raise ValueError((p,a))
    for v in (2*a,a*a-1,a*a+1):
        if not (0 < v < p and pow(v,p//2,p) == 1): raise ValueError((p,a,v))
    count+=1
if next(expected,None) is not None: raise ValueError('missing final primes')
if count != 78354: raise ValueError(count)
print(f'PASS: {count} primes, {3*count} Euler criterion checks; exhaustive trial-division coverage.')
