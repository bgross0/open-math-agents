import Mathlib
namespace OMA.R_Erdos427_erdos_427_variants_shiu_R1
def H1 : Prop := ∀ (k a q N : ℕ), 1 ≤ k → 1 ≤ q → a.gcd q = 1 →
    let good : ℕ → Bool := fun i => decide (Nat.nth Nat.Prime i ≡ a [MOD q])
    ∃ l r : ℕ, N < l ∧
      (k - 1) * (((Finset.Ico l r).filter (fun i => good i = false)).card + 1) <
        ((Finset.Ico l r).filter (fun i => good i = true)).card
end OMA.R_Erdos427_erdos_427_variants_shiu_R1
section
variable (primeRun_far : ∀ k a q N : ℕ, 1 ≤ k → 1 ≤ q → a.gcd q = 1 → ∃ l, N < l ∧ ∀ i ∈ Finset.Ico l (l+k), Nat.nth Nat.Prime i ≡ a [MOD q])

private theorem surplus_of_run (good : ℕ → Bool) (k m : ℕ) (hk : 0 < k)
    (hm : ∀ i ∈ Finset.Ico m (m+k), good i = true) :
    (k-1) * (((Finset.Ico m (m+k)).filter (fun i => good i = false)).card + 1) <
      ((Finset.Ico m (m+k)).filter (fun i => good i = true)).card := by
  have noBad : (Finset.Ico m (m+k)).filter (fun i => good i = false) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun i hi => by simp [hm i hi]
  simpa [noBad, Finset.filter_true_of_mem hm, Nat.card_Ico] using Nat.sub_lt hk Nat.zero_lt_one

include primeRun_far in
theorem OMA.solution : OMA.R_Erdos427_erdos_427_variants_shiu_R1.H1 := by
  intro k a q N hk hq hcop
  obtain ⟨m, hm, hrun⟩ := primeRun_far k a q N hk hq hcop
  refine ⟨m, m+k, hm, ?_⟩
  exact surplus_of_run _ k m hk (fun i hi => decide_eq_true (hrun i hi))

end
