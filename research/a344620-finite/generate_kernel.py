"""Generate exact, packed witnesses. All claims are rechecked by the Lean kernel.

The small-divisor screen avoids evaluating Nat.Prime. Composite survivors are
also given witnesses; no external primality result is trusted by the proof.
"""
import argparse
import json
from pathlib import Path
from verify import jacobi

HERE = Path(__file__).resolve().parent
SMALL = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
         53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 151]


def certificate(b):
    witnesses = []
    for p in range(2000*b+1, 2000*b+2000, 2):
        if p <= 828 or any(p % q == 0 for q in SMALL):
            continue
        a = next(a for a in range(2, 79) if a*a+1 < p and
                 all(jacobi(v, p) == 1 for v in (2*a, a*a-1, a*a+1)))
        witnesses.append(a)
    packed = 0
    for a in reversed(witnesses):
        packed = 79*packed + a
    return packed, len(witnesses)


def generate(blocks, output, full, baseline=True):
    if baseline:
        support = (HERE / 'KernelSupport.lean').read_text()
    else:
        from generate_fast_support import build_support
        support = build_support()
    tactic = 'decide +kernel' if baseline else 'decide'
    parts = [support, '\nnamespace A344620Finite\n']
    count = 0
    for b in blocks:
        code, n = certificate(b)
        count += n
        parts.append(f'''set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem block_{b:03d} : block {b} :=
  cert_block {b} {code} (by {tactic})

''')
    if full:
        # The original proof's case-split tree is reused, without its computations.
        original = (HERE / 'FiniteA344620.lean').read_text()
        groups = original[original.index('private theorem group_00'):original.index('private theorem symbol_one')]
        parts.append(groups)
        parts.append('''/-- Every prime from 829 to one million has a witness parameter at most 78. -/
theorem finite_jacobi (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) :
    ∃ a ∈ Finset.Icc 2 (p-2).sqrt, a ≤ 78 ∧
      jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3 :=
  finite_from_blocks allBlocks p hp hlo hhi
''')
    parts.append('end A344620Finite\n')
    output.write_text(''.join(parts))
    print(json.dumps({'blocks': len(blocks), 'witnesses': count,
                      'bytes': output.stat().st_size, 'output': str(output)}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--benchmark', action='store_true')
    parser.add_argument('--tables', action='store_true', help='Experimental residue-table evaluator')
    parser.add_argument('--count', type=int, help='Generate this many initial blocks without the final theorem')
    parser.add_argument('--output', type=Path, default=HERE / 'KernelA344620.lean')
    args = parser.parse_args()
    if args.count is not None and not 1 <= args.count <= 500:
        parser.error('--count must be between 1 and 500')
    if args.count is not None and args.benchmark:
        parser.error('--count and --benchmark are mutually exclusive')
    blocks = (list(range(args.count)) if args.count is not None else
              [0, 50, 100, 150, 200, 250, 277, 350, 400, 499] if args.benchmark else list(range(500)))
    generate(blocks, args.output, not args.benchmark and args.count is None, not args.tables)
