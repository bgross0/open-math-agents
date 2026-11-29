import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1.R1.H1.R1
-- Credit: @bgross0
-- H2 := ∃ A : ℕ, ∀ (a e : ℕ) (P : Finset ℕ),     (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 5 ∉ P → 7 ∈ P → 13 ∈ P →     e % 4 = 2 →     (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =       2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p →     (∀ k ∈ ([3,4,5,6,10,11,16,17,22,24,26,29,34,37,38,41,46,53,59,74,82,83,86,89,94,97,98,107,113,118,122,131,133,134,137,146,149,173] : List ℕ), a % (2*k) ≠ k) →     (e = 2 ∨ (42 ≤ e ∧ ∃ q ∈ P, ∃ r ∈ P, q ∣ (5 ^ e + 1) / 26 ∧       q % 125 ≠ 1 ∧ q % 125 ≠ 124 ∧ q ≠ 13 ∧ r ≠ 7 ∧ r ≠ 13 ∧ r ∣ q + 1)) →     (2 ^ a + 1).factorization 5 = 1 →     1 + (∑ p ∈ P, (p+1).factorization 5) = e → a ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  sorry

