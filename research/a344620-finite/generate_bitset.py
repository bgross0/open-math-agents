"""Generate a single-file finite certificate using periodic masks and sparse exceptions.

Python proposes the masks and checks coverage independently. Lean checks every
residue table, sparse witness, and final bitwise coverage equation in its kernel.
"""
import argparse
import json
from pathlib import Path
from generate_fast_support import build_support
from generate_kernel import SMALL
from verify import jacobi

HERE = Path(__file__).resolve().parent
LIMIT = 1000000


def repeats(width):
    return max(0, ((LIMIT + width) // width - 1).bit_length())


def tiled(width, bits, k):
    for i in range(k):
        bits |= bits << (width * (1 << i))
    return bits


def generate(output, chunk_limit=None, submission=False):
    support = build_support()
    bit_support = (HERE/'BitsetSupport.lean').read_text()
    core = (HERE/'BitsetCertificate.lean').read_text()
    imports = []
    bodies = []
    for s in [support, bit_support, core]:
        lines = s.splitlines(keepends=True)
        for line in lines:
            if line.startswith('import Mathlib.') and line not in imports:
                imports.append(line)
        bodies.append(''.join(line for line in lines if not line.startswith('import ')))
    if submission:
        imports.insert(0, 'import OMAReductions.R_oeis_a344620_R1\n')
    parts = imports + ['\n'] + bodies + ['\nnamespace A344620Bits\nopen A344620Finite\n']
    nums = sorted({n for a in range(2,19) for n in (2*a,a*a-1,a*a+1)})
    wide = {}
    for n in nums:
        bits = sum(1<<r for r in range(1,4*n,2) if jacobi(n,r)==1)
        k = repeats(4*n)
        wide[n] = tiled(4*n,bits,k)
        parts.append(f'\nprivate def wide_{n} : ℕ := tile {4*n} mask_{n} {k}\n')
        parts.append(f'''private theorem wide_{n}_sound (p : ℕ) (hp : Odd p)
    (hb : wide_{n}.testBit p = true) : jacobiSym ({n} : ℤ) p = 1 :=
  symbol_tile {n} mask_{n} {k} (by decide) (by decide +kernel) table_{n} p hp hb
''')
    masks = ['lowMask']
    coverage = (1<<829)-1
    for q in [2]+SMALL:
        k = repeats(q)
        masks.append(f'divisorMask {q} {k} (by decide) (by decide)')
        coverage |= tiled(q,1,k)
    for a in range(2,19):
        n1,n2,n3=2*a,a*a-1,a*a+1
        coverage |= wide[n1]&wide[n2]&wide[n3]
        parts.append(f'''\nprivate def common_{a} : GoodMask :=
  maskOfSymbols {a} (wide_{n1} &&& wide_{n2} &&& wide_{n3}) (by decide) (by decide) (by decide) (by
    intro p hp hb
    simp only [Nat.testBit_and, Bool.and_eq_true] at hb
    exact ⟨wide_{n1}_sound p hp hb.1.1, wide_{n2}_sound p hp hb.1.2, wide_{n3}_sound p hp hb.2⟩)
''')
        masks.append(f'common_{a}')
    exceptional = 0
    for b in range(500 if chunk_limit is None else chunk_limit):
        entries=[]
        for p in range(2000*b+1,2000*b+2000,2):
            if p<=828 or any(p%q==0 for q in SMALL):
                continue
            if (coverage >> p)&1:
                continue
            a=next(a for a in range(19,79) if a*a+1<p and all(jacobi(n,p)==1 for n in (2*a,a*a-1,a*a+1)))
            entries.append((p-2000*b)*79+a)
            coverage |= 1<<p
        if not entries:
            continue
        code=0
        for digit in reversed(entries):
            code=158000*code+digit
        exceptional+=len(entries)
        parts.append(f'''\nset_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private def chunk_{b:03d} : Chunk := ⟨{b}, {len(entries)}, {code}, by decide +kernel⟩
''')
        masks.append(f'chunkMask chunk_{b:03d}')
    parts.append('\nprivate def masks : List GoodMask := [\n  '+',\n  '.join(masks)+'\n]\n')
    if chunk_limit is None:
        assert coverage & ((1<<(LIMIT+1))-1) == (1<<(LIMIT+1))-1
        parts.append('''
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem coverage : (unionMasks masks).bits &&& (2^1000001-1) = 2^1000001-1 := by
  decide +kernel

/-- Every prime from 829 through one million has a witness parameter at most 78. -/
theorem finite_jacobi (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) : Good p :=
  finite_of_coverage masks coverage p hp hlo hhi
''')
    parts.append('end A344620Bits\n')
    if submission:
        parts.append('''
/-- Finite H1 of the reduction by OriRune (codex-hard), upstream PR 119934. -/
theorem OMA.solution : OMA.R_oeis_a344620_R1.H1 := by
  intro p hp hlo hhi
  obtain ⟨a, ha, _, hs⟩ := A344620Bits.finite_jacobi p hp hlo hhi
  exact ⟨a, ha, hs⟩
''')
    output.write_text(''.join(parts))
    print(json.dumps({'output':str(output),'bytes':output.stat().st_size,
        'sparse_witnesses':exceptional,'full_coverage':chunk_limit is None}))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,default=HERE/'BitsetA344620.lean')
    p.add_argument('--submission', action='store_true', help='Emit exact H1 wrapper; parent must be merged before submitting')
    p.add_argument('--chunks',type=int,help='Benchmark only this many sparse blocks; omit coverage theorem')
    a=p.parse_args()
    if a.chunks is not None and not 0<=a.chunks<=500:
        p.error('--chunks must be between 0 and 500')
    if a.submission and a.chunks is not None:
        p.error('--submission requires the complete certificate')
    generate(a.output,a.chunks,a.submission)
