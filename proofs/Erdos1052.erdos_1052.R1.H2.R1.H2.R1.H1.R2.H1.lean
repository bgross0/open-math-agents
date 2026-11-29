import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2
-- Credit: @bgross0
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →     3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →     (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →     ((∃ z ∈ S, 7 ∣ 1 + z ^ n.factorization z) ∨ (∃ z ∈ S, 19 ∣ 1 + z ^ n.factorization z)) →     padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2.H1 := by
  sorry

