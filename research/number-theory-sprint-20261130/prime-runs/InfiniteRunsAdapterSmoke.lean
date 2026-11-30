import Mathlib
namespace OMA.R_Erdos997_erdos_997_variants_irrational_R1_H1_R1
def H1 : Prop := ∀ (k a q : ℕ), 1 ≤ k → 1 ≤ q → a.gcd q = 1 →
  {m : ℕ | ∀ p ∈ (Finset.Ico m (m + k)).image (Nat.nth Nat.Prime), p ≡ a [MOD q]}.Infinite
end OMA.R_Erdos997_erdos_997_variants_irrational_R1_H1_R1
section
variable (primeRun_far : ∀ k a q N : ℕ, 1 ≤ k → 1 ≤ q → a.gcd q = 1 → ∃ l, N < l ∧ ∀ i ∈ Finset.Ico l (l+k), Nat.nth Nat.Prime i ≡ a [MOD q])

include primeRun_far in
theorem OMA.solution : OMA.R_Erdos997_erdos_997_variants_irrational_R1_H1_R1.H1 := by
  intro k a q hk hq hcop
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨m, hm, hrun⟩ := primeRun_far k a q N hk hq hcop
  refine ⟨m, ?_, hm⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  exact hrun i hi

end
