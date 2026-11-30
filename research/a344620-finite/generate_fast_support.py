"""Generate kernel-checked Jacobi residue tables for common witness parameters.

For each positive numerator n, jacobiSym.mod_right' reduces an odd denominator
modulo 4*n. A finite kernel check certifies every set bit of the residue mask.
No external computation is trusted: incorrect masks fail the Lean proof.
"""
import argparse
from pathlib import Path
from verify import jacobi

HERE = Path(__file__).resolve().parent


def build_support():
    s=(HERE / 'KernelSupport.lean').read_text()
    start=s.index('abbrev passes')
    end=s.index('def block ',start)
    parts=['''def tableCheck (n bits : ℕ) : Bool := (List.range (4*n)).all fun r =>
  !(bits.testBit r) || decide (r=1) || (decide (r%2=1) && decide (jac 32 n r=1))

theorem table_sound (n bits : ℕ) (hn : 0 < n) (hc : tableCheck n bits = true)
    (p : ℕ) (hp : Odd p) (hb : bits.testBit (p % (4*n)) = true) : jacobiSym (n : ℤ) p = 1 := by
  rw [jacobiSym.mod_right' n hp]
  have hr := List.all_eq_true.mp hc (p % (4*n)) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hr
  rcases hr with h1 | ⟨ho,hj⟩
  · simp [h1]
  · by_cases h1 : p % (4*n) = 1
    · simp [h1]
    · have hgt : 1 < p % (4*n) := by omega
      exact (jac_correct 32 n (p % (4*n)) ho hgt (by omega)).symm.trans hj
''']
    nums=sorted({n for a in range(2,19) for n in (2*a,a*a-1,a*a+1)})
    for n in nums:
     bits=sum(1<<r for r in range(1,4*n,2) if jacobi(n,r)==1)
     parts.append(f'\ndef mask_{n} : ℕ := {bits}\nset_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\nprivate theorem table_{n} : tableCheck {n} mask_{n} = true := by decide +kernel\n')
    parts.append('\ndef fastPass (p : ℕ) : ℕ → Bool\n')
    for a in range(2,19):
     ns=(2*a,a*a-1,a*a+1)
     parts.append(f'  | {a} => '+' && '.join(f'mask_{n}.testBit (p % {4*n})' for n in ns)+'\n')
    parts.append('''  | a => decide (jac 32 (2*a) p = 1) && decide (jac 32 (a^2-1) p = 1) &&
    decide (jac 32 (a^2+1) p = 1)

theorem fastPass_sound (p a : ℕ) (hp : Odd p) (hgt : 1 < p) (h : fastPass p a = true) :
    jacobiSym (2*a : ℕ) p = 1 ∧ jacobiSym (a^2-1 : ℕ) p = 1 ∧ jacobiSym (a^2+1 : ℕ) p = 1 := by
  unfold fastPass at h
  split at h
''')
    for a in range(2,19):
     ns=(2*a,a*a-1,a*a+1)
     parts.append('  · simp only [Bool.and_eq_true] at h\n    exact ⟨'+', '.join(f'table_sound {n} mask_{n} (by decide) table_{n} p hp h.{pos}' for n,pos in zip(ns,['1.1','1.2','2']))+'⟩\n')
    parts.append('''  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ho : p%2=1 := Nat.odd_iff.mp hp
    exact ⟨(jac_correct 32 (2*a) p ho hgt (by omega)).symm.trans h.1.1,
      (jac_correct 32 (a^2-1) p ho hgt (by omega)).symm.trans h.1.2,
      (jac_correct 32 (a^2+1) p ho hgt (by omega)).symm.trans h.2⟩

abbrev passes (p a : ℕ) : Prop := 2 ≤ a ∧ a^2+1 < p ∧ fastPass p a = true
''')
    s=s[:start]+''.join(parts)+s[end:]
    s=s.replace('obtain ⟨a, ha, hbound, h1, h2, h3⟩ := hc hlo hp','obtain ⟨a, ha, hbound, hfast⟩ := hc hlo hp\n  obtain ⟨h1,h2,h3⟩ := fastPass_sound p a.val (Nat.odd_iff.mpr ho) (by omega) hfast')
    a=s.index('  rw [← jac_correct',s.index('theorem finite_from_blocks'))
    b=s.index('  norm_num',a)
    s=s[:a]+'  rw [h1,h2,h3]\n'+s[b:]
    return s


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=HERE / 'FastSupport.lean')
    args = parser.parse_args()
    args.output.write_text(build_support())
