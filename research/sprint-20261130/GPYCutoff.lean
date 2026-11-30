import Mathlib

/-! A uniform modulus cutoff for shifted endpoints in the GPY estimate.
This is an auxiliary lemma, not a complete catalogue solution. -/

open Filter Real
open scoped Topology

namespace SprintGPY

theorem eventual_uniform_cutoff (θ B : ℝ) (hθ : θ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, (N : ℝ) ≤ t → t ≤ 3 * (N : ℝ) →
      ⌊(N : ℝ) ^ (max θ 0)⌋₊ ≤ ⌊Real.sqrt t / (Real.log t) ^ B⌋₊ := by
  let r : ℝ := max θ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hrhalf : r < 1 / 2 := max_lt hθ (by norm_num)
  have hd : 0 < 1 / 2 - r := sub_pos.mpr hrhalf
  have hsmall : ∀ᶠ t : ℝ in atTop, (Real.log t) ^ B ≤ t ^ (1 / 2 - r) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop B hd).bound
      (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (2 : ℝ)] with t ht ht2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) B),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) (1 / 2 - r)), one_mul] using ht
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  have hNT : ∀ᶠ N : ℕ in atTop, T ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)
  filter_upwards [hNT, eventually_ge_atTop (3 : ℕ)] with N hN hN3
  intro t hNt _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have ht2 : (2 : ℝ) < t := by linarith
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  apply Nat.floor_mono
  apply (Real.rpow_le_rpow hN0 hNt hr).trans
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog B)).mpr
  calc
    t ^ r * (Real.log t) ^ B ≤ t ^ r * t ^ (1 / 2 - r) :=
      mul_le_mul_of_nonneg_left (hT t (hN.trans hNt)) (Real.rpow_nonneg ht0.le _)
    _ = Real.sqrt t := by
      rw [← Real.rpow_add ht0, show r + (1 / 2 - r) = (1 / 2 : ℝ) by ring,
        ← Real.sqrt_eq_rpow]

end SprintGPY

#print axioms SprintGPY.eventual_uniform_cutoff
