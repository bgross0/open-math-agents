"""Kernel-check all finite certificates in cached modules, then audit their theorem.

Run through `lake env python3` in the pinned formal-conjectures checkout. These
research modules are not an eligible single-file catalogue submission.
"""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
# Keep the baseline evaluator: its small groups have the best measured runtime.
from generate_kernel import certificate


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, default=Path.home() / '.local/share/oma/a344620-shards-v1')
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    if not 1 <= args.workers <= 4:
        parser.error('workers must be between 1 and 4')
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    if not (HERE / 'FiniteA344620.lean').exists():
        raise SystemExit('Run research/a344620-finite/generate_lean.py first.')
    toolchain = subprocess.check_output(['lean', '--version'], text=True).strip()
    if 'version 4.33.1,' not in toolchain:
        raise SystemExit('Wrong Lean toolchain: ' + toolchain)
    fc = Path.cwd()
    pins = {
        'formal_conjectures': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        'mathlib': subprocess.check_output(['git', '-C', str(fc / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'], text=True).strip(),
    }
    if pins != {'formal_conjectures': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
                'mathlib': '0df444a360eaa60ab8c11dca51a86af692955474'}:
        raise SystemExit('Dependency pins differ: ' + repr(pins))
    env = os.environ.copy()
    env['LEAN_PATH'] = str(cache) + ':' + env.get('LEAN_PATH', '')
    base = (HERE / 'KernelSupport.lean').read_text()
    support_hash = digest(base.encode())

    def compile_module(name, source, dependencies, timeout=180):
        path = cache / (name + '.lean')
        output = cache / (name + '.olean')
        receipt_path = cache / (name + '.json')
        expected = {'source_sha256': digest(source.encode()), 'dependencies': dependencies,
                    'toolchain': toolchain, 'pins': pins}
        if receipt_path.exists() and output.exists() and path.exists():
            old = json.loads(receipt_path.read_text())
            if (all(old.get(k) == v for k, v in expected.items()) and old.get('exit_code') == 0
                    and old.get('olean_sha256') == digest(output.read_bytes())
                    and path.read_text() == source):
                print(name + ': cached kernel verification', flush=True)
                return old
        path.write_text(source)
        start = time.monotonic()
        log = cache / (name + '.log')
        with log.open('w') as handle:
            result = subprocess.run(['/usr/bin/time', '-v', 'timeout', '--kill-after=10s', str(timeout),
                                     'lean', '-j', '1', '-M', '5000', '-R', str(cache),
                                     '-o', str(output), str(path)],
                                    env=env, stdout=handle, stderr=subprocess.STDOUT)
        receipt = dict(expected, exit_code=result.returncode, elapsed_seconds=round(time.monotonic()-start, 3))
        if result.returncode == 0:
            receipt['olean_sha256'] = digest(output.read_bytes())
        receipt_path.write_text(json.dumps(receipt, indent=2) + '\n')
        print(f'{name}: exit {result.returncode}, {receipt["elapsed_seconds"]} s', flush=True)
        if result.returncode:
            raise RuntimeError(f'{name} failed; inspect {log}')
        return receipt

    compile_module('A344620Support', base, {})
    jobs = []
    for group in range(50):
        source = 'import A344620Support\nnamespace A344620Finite\n'
        for b in range(10*group, 10*group+10):
            code, _ = certificate(b)
            source += (f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\n'
                       f'theorem block_{b:03d} : block {b} := cert_block {b} {code} (by decide +kernel)\n')
        source += 'end A344620Finite\n'
        jobs.append((f'A344620Chunk{group:02d}', source, {'support_sha256': support_hash}))
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = [pool.submit(compile_module, *job) for job in jobs]
        try:
            for future in concurrent.futures.as_completed(futures):
                future.result()
            receipts = [future.result() for future in futures]
        except BaseException:
            for future in futures:
                future.cancel()
            raise
    original = (HERE / 'FiniteA344620.lean').read_text()
    groups = original[original.index('private theorem group_00'):original.index('private theorem symbol_one')]
    source = ''.join(f'import A344620Chunk{i:02d}\n' for i in range(50))
    source += '\nnamespace A344620Finite\n' + groups
    source += '''
/-- Every prime from 829 to one million has a witness parameter at most 78. -/
theorem finite_jacobi (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) :
    ∃ a ∈ Finset.Icc 2 (p-2).sqrt, a ≤ 78 ∧
      jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3 :=
  finite_from_blocks allBlocks p hp hlo hhi
end A344620Finite
#print axioms A344620Finite.finite_jacobi
'''
    deps = {job[0]: r['olean_sha256'] for job, r in zip(jobs, receipts)}
    final = compile_module('A344620Complete', source, deps, timeout=300)
    log = (cache / 'A344620Complete.log').read_text()
    report = re.search(r"'A344620Finite\.finite_jacobi' depends on axioms:\s*\[(.*?)\]", log, re.S)
    expected_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
    if not report or {x.strip() for x in report[1].split(',')} != expected_axioms:
        raise RuntimeError('Final axiom audit differs; inspect ' + str(cache / 'A344620Complete.log'))
    manifest = {'toolchain': toolchain, 'pins': pins, 'blocks': 500,
                'final': final, 'axioms': ['propext', 'Classical.choice', 'Quot.sound'],
                'submission_eligible': False, 'note': 'Sharded local kernel proof; not a single-file catalogue submission.'}
    (cache / 'VERIFIED.json').write_text(json.dumps(manifest, indent=2) + '\n')
    print('Complete finite theorem kernel-checked and axiom-audited. Research modules only.', flush=True)


if __name__ == '__main__':
    main()
