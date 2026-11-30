import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1
section
variable (accepted_parent_bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2)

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

private lemma insert_bound {B : ℕ}
    (base : ∀ p : ℕ, p.Prime → 400 < p → p%3=2 → ∀ T : Finset ℕ,
      (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661}:Finset ℕ)) →
      (2^p+1)*(∏r∈T,(r+1))=2^(p-11)*2187*(∏r∈T,r) → p ≤ B)
    {p q v c : ℕ} {R : Finset ℕ} (pp : p.Prime) (big : 20000 < p) (pm : p%3=2)
    (qp : q.Prime) (q3 : 3 < q) (qsmall : q < 53)
    (qban : q ∉ ({7,17,67,83,331,661}:Finset ℕ))
    (hv : 11 ≤ v) (vp : v ≤ p)
    (hc : (q+1)*c=2^(v-11)*2187*q)
    (pr : ∀ r∈R, r.Prime ∧ 53≤r ∧ r∉({7,17,23,31,47,67,83,331,661}:Finset ℕ))
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*c*(∏r∈R,r)) : p ≤ B := by
  have hq : q ∉ R := by intro h; have := (pr q h).2.1; omega
  apply base p pp (by omega) pm (insert q R)
  · intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact ⟨qp,q3,qban⟩
    · obtain ⟨rp,rs,rb⟩ := pr r hr
      refine ⟨rp, by omega, ?_⟩
      simp only [mem_insert, mem_singleton, not_or] at rb ⊢
      tauto
  · exact insert_balance hv vp hq hc bal


include accepted_parent_bound in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  obtain ⟨B,hB⟩ := accepted_parent_bound
  refine ⟨B, ?_⟩
  intro p pp big pm K v c L hcase R pr _uniq bal
  simp only [mem_insert, mem_singleton] at hcase
  rcases hcase with h | h | h
  · cases h
    exact insert_bound hB pp big pm (q:=23) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by decide) pr bal
  · cases h
    exact insert_bound hB pp big pm (q:=31) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by decide) pr bal
  · cases h
    exact insert_bound hB pp big pm (q:=47) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by decide) pr bal

end
