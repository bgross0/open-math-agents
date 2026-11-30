import Mathlib

namespace TernarySupport
def weight (X : Finset ℕ) : ℚ := ∏ r ∈ X, (1 + 1/(r:ℚ))
def tops (K : Finset ℕ) : Finset ℕ := K.filter (fun t => ∀ r ∈ K, ¬ t ∣ r+1)
def spent (K : Finset ℕ) : ℕ := ∑ r ∈ K, (r+1).factorization 3
end TernarySupport

namespace SharpCheck
open TernarySupport (weight tops spent)
def Inv (X : Finset ℕ) (num den : ℕ) (ts : List ℕ) (H sp : ℕ) : Prop :=
  0 < den ∧ (num : ℚ) / den = weight (X.filter (· ≤ H)) ∧ ts.Nodup ∧
    ts.toFinset = tops (X.filter (· ≤ H)) ∧ sp = spent (X.filter (· ≤ H))

theorem singleton_inv {q H : ℕ} {R : Finset ℕ} (hq : 1 < q) (hqH : q ≤ H)
    (hR : ∀ r ∈ R, H < r) :
    Inv (insert q R) (q+1) q [q] H ((q+1).factorization 3) := by
  classical
  have hf : (insert q R).filter (· ≤ H) = {q} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr | hr, hle⟩
      · exact hr
      · have := hR r hr
        omega
    · rintro rfl
      exact ⟨Or.inl rfl, hqH⟩
  have hqd : ¬ q ∣ q+1 := by
    intro hd
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl q)).mpr hd
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    omega
  unfold Inv
  rw [hf]
  refine ⟨by omega, ?_, by simp, ?_, ?_⟩
  · simp only [weight, Finset.prod_singleton, Nat.cast_add, Nat.cast_one]
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    field_simp
  · change ({q} : Finset ℕ) = tops {q}
    ext r
    simp only [tops, Finset.mem_filter, Finset.mem_singleton]
    simp only [forall_eq]
    constructor
    · rintro rfl
      exact ⟨rfl, hqd⟩
    · exact And.left
  · simp [spent]
end SharpCheck

#print axioms SharpCheck.singleton_inv
