"""Generate an uncompiled Lean candidate for the pending finite H1 step."""
from pathlib import Path
out=Path(__file__).with_name('FiniteA344620.lean')
head='''import Mathlib

namespace A344620Finite

-- Bounded binary exponentiation in any monoid.
private def fastPow {R : Type*} [Monoid R] (x : R) (n : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 => (if n % 2 = 0 then 1 else x) * fastPow (x*x) (n/2) k

private theorem fastPow_eq {R : Type*} [Monoid R] (x : R) (n k : ℕ)
    (h : n < 2^k) : fastPow x n k = x^n := by
  induction k generalizing x n with
  | zero =>
    have hn : n = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using h
    simp [fastPow, hn]
  | succ k ih =>
    rw [pow_succ] at h
    have hd : n/2 < 2^k := by omega
    rw [fastPow, ih (x*x) (n/2) hd, ← pow_two, ← pow_mul]
    split_ifs with he
    · rw [one_mul, show 2*(n/2)=n by omega]
    · calc
        x * x ^ (2*(n/2)) = x ^ (1 + 2*(n/2)) := by rw [pow_add, pow_one]
        _ = x^n := by congr 1; omega

private abbrev passes (p a : ℕ) : Prop :=
  2 ≤ a ∧ a^2+1 < p ∧
  fastPow ((2*a : ℕ) : ZMod p) (p/2) 20 = 1 ∧
  fastPow ((a^2-1 : ℕ) : ZMod p) (p/2) 20 = 1 ∧
  fastPow ((a^2+1 : ℕ) : ZMod p) (p/2) 20 = 1

-- 500 disjoint blocks of 1000 odd integers. No native evaluation axiom.
private abbrev block (b : ℕ) : Prop :=
  ∀ i : Fin 1000, let p := 2*(1000*b+i.val)+1
    828 < p → p.Prime → ∃ a : Fin 79, passes p a.val

'''
parts=[head]
for b in range(500):
    parts.append(f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\nprivate theorem block_{b:03d} : block {b} := by decide +kernel\n\n')
# Avoid 500 simultaneous interval_cases goals by splitting into 20 groups of 25.
for g in range(20):
    lo,hi=25*g,25*g+25
    parts.append(f'private theorem group_{g:02d} (b : ℕ) (hl : {lo} ≤ b) (hu : b < {hi}) : block b := by\n  interval_cases b\n')
    for b in range(lo,hi):parts.append(f'  · exact block_{b:03d}\n')
    parts.append('\n')
parts.append('private theorem allBlocks (b : ℕ) (hb : b < 500) : block b := by\n')
for g in range(19):
    parts.append(f'  by_cases h{g} : b < {25*(g+1)}\n  · exact group_{g:02d} b (by omega) h{g}\n')
parts.append('  exact group_19 b (by omega) hb\n\n')
parts.append('''private theorem symbol_one {p r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : 0 < r) (hrp : r < p) (hbits : p/2 < 2^20)
    (h : fastPow (r : ZMod p) (p/2) 20 = 1) : jacobiSym r p = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr hrp
  have hpow := legendreSym.eq_pow p (r : ℤ)
  simp only [Int.cast_natCast] at hpow
  rw [← fastPow_eq (r : ZMod p) (p/2) 20 hbits, h] at hpow
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rcases legendreSym.eq_one_or_neg_one p (a := (r : ℤ)) (by simpa using hn) with hpos | hneg
  · exact hpos
  · rw [hneg, Int.cast_neg, Int.cast_one] at hpow
    have hz : (2 : ZMod p) = 0 := by linear_combination -hpow
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega

/-- Stronger than the finite hypothesis in the pending A344620 R1 reduction:
all witnesses can be chosen with parameter at most 78. -/
theorem finite_jacobi (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) :
    ∃ a ∈ Finset.Icc 2 (p-2).sqrt, a ≤ 78 ∧
      jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3 := by
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let b := p / 2000
  let i := (p/2) % 1000
  have hb : b < 500 := by dsimp [b]; omega
  have hi : i < 1000 := Nat.mod_lt _ (by decide)
  have he : 2*(1000*b+i)+1=p := by dsimp [b,i]; omega
  have hc := allBlocks b hb ⟨i,hi⟩
  dsimp only at hc
  rw [he] at hc
  obtain ⟨a, ha, hbound, h1, h2, h3⟩ := hc hlo hp
  have hab : a.val ≤ 78 := by have := a.isLt; omega
  have hs : 2*a.val ≤ a.val^2 := by nlinarith
  have hbits : p/2 < 2^20 := by norm_num <;> omega
  refine ⟨a.val, Finset.mem_Icc.mpr ⟨ha, Nat.le_sqrt'.mpr (by omega)⟩, hab, ?_⟩
  rw [symbol_one hp (by omega) (by omega) (by omega) hbits h1,
      symbol_one hp (by omega) (by omega) (by omega) hbits h2,
      symbol_one hp (by omega) (by omega) hbound hbits h3]
  norm_num

end A344620Finite
''')
out.write_text(''.join(parts))
print(out, out.stat().st_size)
