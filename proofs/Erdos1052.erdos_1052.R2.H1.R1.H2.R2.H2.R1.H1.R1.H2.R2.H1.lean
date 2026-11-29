import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H2.R2
-- Credit: @bgross0
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)     let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)     4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →       n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q →       ((∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1) ∨         (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)) →       (S.card + R.card ≤ n.factorization 2 + 1 ∧ 4 ≤ n.factorization 2) ∧         (∃ pmax ∈ S, (∀ p ∈ S, p ≤ pmax) ∧           pmax ∣ (2 ^ (n.factorization 2) + 1) * ∏ r ∈ R, (1 + r ^ (n.factorization r))) ∧         2 * q ^ 2 ≤ ∏ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  sorry

