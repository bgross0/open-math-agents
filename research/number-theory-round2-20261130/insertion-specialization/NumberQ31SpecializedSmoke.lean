import NumberPrefixProfile
namespace SharpCheck
open TernarySupport (weight tops spent)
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

open Finset
private lemma insert_balance {p q v c : ℕ} {R : Finset ℕ}
    (hv : 11 ≤ v) (hp : v ≤ p) (hq : q ∉ R)
    (hc : (q + 1) * c = 2 ^ (v - 11) * 2187 * q)
    (he : (2 ^ p + 1) * (∏ r ∈ R, (r+1)) = 2 ^ (p-v) * c * (∏ r ∈ R, r)) :
    (2 ^ p + 1) * (∏ r ∈ insert q R, (r+1)) =
      2 ^ (p-11) * 2187 * (∏ r ∈ insert q R, r) := by
  rw [prod_insert hq, prod_insert hq]
  calc
    (2 ^ p + 1) * ((q+1) * ∏ r ∈ R, (r+1)) =
        (q+1) * ((2 ^ p + 1) * (∏ r ∈ R, (r+1))) := by ring
    _ = (q+1) * (2 ^ (p-v) * c * (∏ r ∈ R, r)) := by rw [he]
    _ = (2 ^ (p-v) * ((q+1)*c)) * (∏ r ∈ R, r) := by ring
    _ = (2 ^ (p-v) * (2 ^ (v-11) * 2187 * q)) * (∏ r ∈ R, r) := by rw [hc]
    _ = (2 ^ ((p-v)+(v-11)) * 2187) * (q * ∏ r ∈ R, r) := by rw [pow_add]; ring
    _ = _ := by rw [show p-v+(v-11)=p-11 by omega]

section
variable (restricted31_refuted : SharpCheck.Refuted (BalanceProfile.sharpCfg 11 7 66) (32,31,[31],52,0))
include restricted31_refuted in

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  refine ⟨2^66, ?_⟩
  intro p pp big pm R pr _uniq bal _terminal
  by_contra! hpB
  have hq : 31 ∉ R := by intro h; have := (pr 31 h).2.1; omega
  have hT : ∀ r ∈ insert 31 R, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661}:Finset ℕ) := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · decide
    · obtain ⟨rp,rs,rb⟩ := pr r hr
      refine ⟨rp, by omega, ?_⟩
      simp only [mem_insert, mem_singleton, not_or] at rb ⊢
      tauto
  have E := insert_balance (p:=p) (q:=31) (v:=16) (c:=67797)
    (by decide) (by omega) hq (by decide) bal
  have c : BalanceProfile.Data 11 7 (2^66) (insert 31 R) :=
    BalanceProfile.extract pp (by omega) pm (by omega) hpB hT E
  have hI : SharpCheck.Inv (insert 31 R) 32 31 [31] 52 0 := by
    have h := SharpCheck.singleton_inv (q:=31) (H:=52) (R:=R)
      (by decide) (by decide) (fun r hr => by have := (pr r hr).2.1; omega)
    have hf : (32 : ℕ).factorization 3 = 0 := by decide +kernel
    simpa only [hf] using h
  exact restricted31_refuted (insert 31 R) c
    (BalanceProfile.sharp_cuts c (by decide)) hI

end
