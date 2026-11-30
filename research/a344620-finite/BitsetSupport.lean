import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

namespace A344620Bits

/-- Repeat a width-w bit pattern 2^k times. Kernel arithmetic operates on whole masks. -/
def tile (w bits : ℕ) : ℕ → ℕ
  | 0 => bits
  | k+1 => tile w bits k ||| (tile w bits k <<< (w * 2^k))

theorem tile_testBit (w bits k : ℕ) (hb : bits < 2^w) (i : ℕ) :
    (tile w bits k).testBit i = (decide (i < w * 2^k) && bits.testBit (i % w)) := by
  induction k generalizing i with
  | zero =>
    simp only [tile, pow_zero, mul_one]
    by_cases hi : i < w
    · simp [hi, Nat.mod_eq_of_lt hi]
    · have hh : bits < 2^i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
      simp [hi, Nat.testBit_lt_two_pow hh]
  | succ k ih =>
    have he : w * 2^(k+1) = w * 2^k + w * 2^k := by ring
    simp only [tile, Nat.testBit_or, Nat.testBit_shiftLeft, ih, he]
    by_cases hi : i < w * 2^k
    · have hge : ¬ i ≥ w * 2^k := by omega
      have hlt : i < w * 2^k + w * 2^k := by omega
      simp [hi, hge, hlt]
    · have hge : i ≥ w * 2^k := by omega
      have hmod : (i - w * 2^k) % w = i % w := by
        have h := congrArg (fun x => x % w) (Nat.sub_add_cancel hge)
        simpa [Nat.add_mod, Nat.mul_mod] using h
      have hlt : i - w * 2^k < w * 2^k ↔ i < w * 2^k + w * 2^k := by omega
      simp [hi, hge, hmod, hlt]

/-- A set bit in an OR of masks comes from one member of the list. -/
theorem bit_fold_or (xs : List ℕ) (i : ℕ) :
    (xs.foldr (· ||| ·) 0).testBit i = true ↔ ∃ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.testBit_or, ih]

end A344620Bits
