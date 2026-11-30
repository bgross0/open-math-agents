"""Generate, compile, and audit the single-file finite proof under a 6 GiB cgroup.

Run from any directory after installing the pinned environment. This is a
research verifier, not the official catalogue checker or a submission command.
The local systemd user manager must support MemoryMax and MemorySwapMax.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from generate_bitset import generate

HERE = Path(__file__).resolve().parent
FC = Path.home()/'.local/share/oma/formal-conjectures-9097e2f90e66'
CACHE = Path.home()/'.local/share/oma/a344620-bitset-v1'
PINS = {'formal_conjectures':'9097e2f90e66d2f6244209cb1c07f7120d17ec53',
        'mathlib':'0df444a360eaa60ab8c11dca51a86af692955474'}


def main():
    actual = {key:subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
              for key,path in [('formal_conjectures',FC),('mathlib',FC/'.lake/packages/mathlib')]}
    if actual != PINS:
        raise SystemExit('Dependency pins differ: '+repr(actual))
    lake = Path.home()/'.elan/bin/lake'
    toolchain = subprocess.check_output([str(lake),'env','lean','--version'],cwd=FC,text=True).strip()
    if 'version 4.33.1,' not in toolchain:
        raise SystemExit('Wrong Lean toolchain: '+toolchain)
    CACHE.mkdir(parents=True,exist_ok=True)
    source = CACHE/'BitsetA344620.lean'
    generate(source)
    audit = CACHE/'BitsetAudit.lean'
    # State the complete mathematical conclusion explicitly, then audit that theorem.
    audit.write_text(source.read_text()+'''
example : ∀ p : ℕ, p.Prime → 828 < p → p ≤ 1000000 →
    ∃ a ∈ Finset.Icc 2 (p-2).sqrt, a ≤ 78 ∧
      jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3 :=
  A344620Bits.finite_jacobi
#print axioms A344620Bits.finite_jacobi
''')
    unit = f'oma-a344620-bitset-{os.getpid()}'
    runner = CACHE/'run_check.sh'
    runner.write_text('''#!/usr/bin/env bash
set -uo pipefail
group="$(sed -n 's/^0:://p' /proc/self/cgroup)"
for metric in memory.max memory.swap.max; do
  printf 'cgroup.%s=' "$metric"
  cat "/sys/fs/cgroup$group/$metric"
done
/usr/bin/time -v timeout --kill-after=10s 1800 "$1" env lean -j 4 "$2"
result=$?
for metric in memory.peak memory.swap.peak; do
  printf 'cgroup.%s=' "$metric"
  cat "/sys/fs/cgroup$group/$metric"
done
exit "$result"
''')
    command = ['systemd-run','--user','--wait','--pipe','--unit='+unit,
        '--property=MemoryMax=6G','--property=MemorySwapMax=0','--property=CPUQuota=400%',
        '--property=LimitCORE=0','--setenv=LEAN_NUM_THREADS=4','--working-directory='+str(FC),
        '/bin/bash',str(runner),str(lake),str(audit)]
    start=time.monotonic()
    try:
        with (CACHE/'check.log').open('w') as log:
            result=subprocess.run(command,stdout=log,stderr=subprocess.STDOUT)
    except BaseException:
        subprocess.run(['systemctl','--user','stop',unit],check=False)
        raise
    log=(CACHE/'check.log').read_text()
    report=re.search(r"'A344620Bits\.finite_jacobi' depends on axioms:\s*\[(.*?)\]",log,re.S)
    axioms={x.strip() for x in report[1].split(',')} if report else set()
    expected={'propext','Classical.choice','Quot.sound'}
    metrics=dict(re.findall(r'^cgroup\.(memory\.[a-z.]+)=(\d+)$',log,re.M))
    limits_ok=metrics.get('memory.max')==str(6*1024**3) and metrics.get('memory.swap.max')=='0'
    passed=result.returncode==0 and axioms==expected and limits_ok and not re.search(r':\d+:\d+: error',log)
    receipt={'verified':passed,'pins':PINS,'toolchain':toolchain,
        'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
        'source_bytes':source.stat().st_size,'audit_sha256':hashlib.sha256(audit.read_bytes()).hexdigest(),
        'exit_code':result.returncode,'elapsed_seconds':round(time.monotonic()-start,3),
        'axioms':sorted(axioms),'resource_limits':{'memory_bytes':6*1024**3,'swap_bytes':0,'threads':4,'timeout_seconds':1800},
        'cgroup_metrics':metrics,
        'peak_rss_kib':int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',log)[1]) if passed else None,
        'official_checker_run':False,'note':'Standalone finite theorem; catalogue parent still required for exact submission.'}
    (CACHE/'VERIFIED.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt,indent=2))
    if not passed:
        raise SystemExit('Verification failed; inspect '+str(CACHE/'check.log'))


if __name__=='__main__':
    main()
