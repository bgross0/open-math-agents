import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.R1
-- Credit: @bgross0
-- H1 := ∃ B : ℕ, ∀ (b : ℕ) (U : Finset ℕ), ¬ 3 ∣ 23 + b →     ((∀ q ∈ U, q.Prime ∧ q ∉ ({2, 3, 5, 7, 11, 13, 19, 23, 31, 61, 367, 5503} : Finset ℕ)) ∧       b = ∑ q ∈ U, (q + 1).factorization 2 ∧       b % 2 = 0 ∧ (∑ q ∈ U, (q + 1).factorization 3) = 1 ∧       (2 ^ (23 + b) + 1) * (∏ q ∈ U, (q + 1)) =         2 ^ b * (9 * 367 * 11 * 13 * 19) * ∏ q ∈ U, q) →     (¬11 ∣ 23 + b ∧ ¬13 ∣ 23 + b ∧ ¬17 ∣ 23 + b ∧ ¬19 ∣ 23 + b ∧       ¬23 ∣ 23 + b ∧ ¬25 ∣ 23 + b ∧ ¬29 ∣ 23 + b ∧ ¬37 ∣ 23 + b) →     ((¬11 ∣ 2 ^ (23 + b) + 1) ∧ (∃! q, q ∈ U ∧ 11 ∣ q + 1)) →     (23 + b).Prime → b ≤ B

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1.H1 := by
  sorry

