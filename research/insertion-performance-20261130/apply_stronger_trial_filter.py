#!/usr/bin/env python3
"""Strengthen BOTH prime over-approximations; all literal tables must be rechecked.
Usage: apply_stronger_trial_filter.py INPUT.lean OUTPUT.lean
This is a candidate optimization, not a verified catalogue proof.
"""
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
s = Path(sys.argv[1]).read_text()
g = (here / 'PrimeTrial.lean').read_text()
g = 'namespace PrimeTrial' + g.split('namespace PrimeTrial', 1)[1].split('#print axioms', 1)[0] + 'end PrimeTrial\n\n'
s = s.replace('namespace TernaryCheck', g + 'namespace TernaryCheck', 1)
assert s.count('def keep (r : Nat)') == 1
s = s.replace('def keep (r : Nat)', 'def keepOriginal (r : Nat)', 1)
a = s.index('def keepOriginal (r : Nat)')
b = s.index('/-- `num/den', a)
s = s[:b] + 'def keep (r : Nat) : Bool := PrimeTrial.filter r && keepOriginal r\n\n' + s[b:]
a = s.index('theorem keep_of_prime ')
b = s.index('/- ## Completeness', a)
old = s[a:b].replace('theorem keep_of_prime ', 'theorem keepOriginal_of_prime ').replace('keep r = true', 'keepOriginal r = true').replace('unfold keep\n', 'unfold keepOriginal\n')
new = '''theorem keep_of_prime {r : ℕ} (hr : r.Prime) (h3 : 3 < r) (hx : r ∉ TernaryData.excl) :
    keep r = true := by
  simp only [keep, PrimeTrial.filter_of_prime hr, keepOriginal_of_prime hr h3 hx, Bool.and_self]

'''
s = s[:a] + old + new + s[b:]
s = s.replace('def keepF (', 'def keepFOriginal (', 1)
marker = '/-- `keepF` behind a match on its argument'
assert s.count(marker) == 1
s = s.replace(marker, 'def keepF (r : Nat) : Bool := sel (PrimeTrial.filter r) (keepFOriginal r) false\n\n' + marker, 1)
a = s.index('theorem keepF_eq (')
b = s.index('theorem keepLit_eq', a)
old = s[a:b].replace('theorem keepF_eq (', 'theorem keepFOriginal_eq (').replace('keepF r =', 'keepFOriginal r =').replace('unfold keepF ', 'unfold keepFOriginal ').replace('TernaryCheck.keep', 'TernaryCheck.keepOriginal')
new = '''theorem keepF_eq (r : ℕ) : keepF r = TernaryCheck.keep r := by
  unfold keepF TernaryCheck.keep
  rw [keepFOriginal_eq]
  cases PrimeTrial.filter r <;> rfl

'''
s = s[:a] + old + new + s[b:]
Path(sys.argv[2]).write_text(s)
print(f'Wrote {len(s.encode())} bytes; reference filter strengthened, all tables require revalidation.')
