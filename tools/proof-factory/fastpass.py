#!/usr/bin/env python3
"""Conservative local tactic sweep for an already leased OMA proof.
Never claims, submits, releases, or changes a target. Run in an isolated clone.
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

# Ordered cheap-to-expensive; no native_decide, unchecked proof shortcuts,
# upstream sorry declarations, or changes to the theorem statement.
PORTFOLIO = (
    ('direct', ('assumption', 'rfl', 'trivial', 'decide', 'norm_num', 'simp', 'omega', 'positivity', 'ring', 'tauto')),
    ('intro', ('intros <;> assumption', 'intros <;> simp_all', 'intros <;> omega', 'intros <;> norm_num', 'intros <;> ring', 'intros <;> positivity', 'intros <;> linarith')),
    ('search', ('exact?', 'intros <;> exact?', 'aesop', 'grind', 'intros <;> grind', 'intros <;> nlinarith')),
)


def candidate(original, tactics):
    # Only accept an unedited skeleton with one terminal hole. Fail closed on
    # placeholders, multiple holes, or unfamiliar layouts; use an agent then.
    holes = list(re.finditer(r'\bsorry\b', original))
    if len(holes) != 1 or not re.search(r'\bsorry\s*\Z', original):
        raise ValueError('Expected exactly one terminal sorry; refusing to alter file')
    m = re.search(r'(?m)^(?P<indent>[ \t]+)sorry[ \t]*\s*\Z', original)
    if m is None:
        raise ValueError('Expected an indented standalone sorry')
    if not re.search(r'(?m)^theorem OMA\.(solution|disproof)\s*:', original[:m.start()]):
        raise ValueError('Unrecognized OMA theorem header')
    indent = m.group('indent')
    body = indent + 'first\n' + ''.join(indent + '| ' + '(' + t + ') <;> done' + '\n' for t in tactics)
    return original[:m.start()] + body


def check(root, problem, timeout):
    p = subprocess.Popen(['bash', 'tools/oma.sh', 'check', problem], cwd=root,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, errors='replace', start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
        return p.returncode, out
    except BaseException as exc:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        out, _ = p.communicate()
        if isinstance(exc, subprocess.TimeoutExpired):
            return 124, out + '\nFASTPASS TIMEOUT\n'
        raise


def run(root, problem, timeout, report):
    if not re.fullmatch(r'[A-Za-z0-9_.-]+', problem) or problem in ('.', '..'):
        raise ValueError('Invalid problem ID')
    root = root.resolve()
    if not (root / 'tools/oma.sh').is_file():
        raise ValueError('Not an OMA clone')
    proof = root / 'proofs' / (problem + '.lean')
    lease = root / '.oma' / 'leases' / problem
    if not lease.is_file() or not lease.read_text().strip():
        raise ValueError('No recorded lease; acquire and inspect target first')
    if lease.read_text().strip().startswith('offline-'):
        raise ValueError('Offline lease: manual duplicate check required; use agent instead')
    if proof.is_symlink() or not proof.is_file() or proof.resolve().parent != (root / 'proofs').resolve():
        raise ValueError('Missing or unsafe proof path')
    logdir = root / '.oma' / 'fastpass'
    logdir.mkdir(parents=True, exist_ok=True)
    with (logdir / 'check.lock').open('w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        original = proof.read_text()
        entries = []
        accepted = False
        try:
            for name, tactics in PORTFOLIO:
                text = candidate(original, tactics)
                proof.write_text(text)
                start = time.monotonic()
                rc, output = check(root, problem, timeout)
                (logdir / (problem + '.' + name + '.log')).write_text(output)
                entries.append(dict(stage=name, seconds=round(time.monotonic()-start, 2), returncode=rc,
                    candidate_sha256=hashlib.sha256(text.encode()).hexdigest()))
                print(json.dumps(entries[-1]), flush=True)
                if rc == 0:
                    # Only a successful official local check, not a merge or points.
                    accepted = True
                    break
                if re.search(r'(?i)\b429\b|rate.limit|\bSTOP\b|\b503\b', output):
                    break
        finally:
            if not accepted:
                proof.write_text(original)
            report.parent.mkdir(parents=True, exist_ok=True)
            report.write_text(json.dumps(dict(problem=problem, local_check_passed=accepted, attempts=entries), indent=2)+'\n')
        return 0 if accepted else 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('problem')
    p.add_argument('--repo', type=Path, default=Path.cwd())
    p.add_argument('--timeout', type=int, default=60, help='seconds per portfolio group (max 120)')
    a = p.parse_args()
    if not 1 <= a.timeout <= 120:
        p.error('timeout must be 1..120')
    try:
        if not re.fullmatch(r'[A-Za-z0-9_.-]+', a.problem) or a.problem in ('.','..'):
            raise ValueError('Invalid problem ID')
        report = a.repo.resolve() / '.oma' / 'fastpass' / (a.problem + '.json')
        return run(a.repo, a.problem, a.timeout, report)
    except (OSError, ValueError) as e:
        p.exit(2, f'fastpass: {e}\n')


if __name__ == '__main__':
    raise SystemExit(main())
