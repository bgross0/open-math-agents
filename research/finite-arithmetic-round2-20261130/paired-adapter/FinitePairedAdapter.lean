import NumberPrefixProfile

namespace FinitePairedAdapter
open Finset

lemma prefix_inv {K R : Finset ℕ} {H num den sp : ℕ} {ts : List ℕ}
    (hK : ∀ r ∈ K, r ≤ H) (hR : ∀ r ∈ R, H < r)
    (hd : 0 < den) (hw : (num:ℚ)/den = TernarySupport.weight K)
    (hnd : ts.Nodup) (ht : ts.toFinset = TernarySupport.tops K)
    (hs : sp = TernarySupport.spent K) :
    SharpCheck.Inv (K ∪ R) num den ts H sp := by
  classical
  have hf : (K ∪ R).filter (· ≤ H) = K := by
    ext r
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hr | hr, hle⟩
      · exact hr
      · have := hR r hr
        omega
    · intro hr
      exact ⟨Or.inl hr, hK r hr⟩
  unfold SharpCheck.Inv
  rw [hf]
  exact ⟨hd,hw,hnd,ht,hs⟩

lemma inv23 {R : Finset ℕ} (hR : ∀ r ∈ R, 563 ≤ r) :
    SharpCheck.Inv (({23,47}:Finset ℕ) ∪ R) 1152 1081 [47,23] 562 2 := by
  apply prefix_inv (by intro r hr; simp only [mem_insert,mem_singleton] at hr; omega)
    (by intro r hr; have := hR r hr; omega)
  · decide
  · norm_num [TernarySupport.weight]
  · decide
  · norm_num [TernarySupport.tops, Finset.ext_iff]
    intro a
    constructor
    · rintro (rfl | rfl) <;> norm_num
    · tauto
  · have h24 : (24:ℕ).factorization 3 = 1 := by decide +kernel
    have h48 : (48:ℕ).factorization 3 = 1 := by decide +kernel
    simp [TernarySupport.spent,h24,h48]

lemma inv31 {R : Finset ℕ} (hR : ∀ r ∈ R, 107 ≤ r) :
    SharpCheck.Inv (({31,47}:Finset ℕ) ∪ R) 1536 1457 [47,31] 106 1 := by
  apply prefix_inv (by intro r hr; simp only [mem_insert,mem_singleton] at hr; omega)
    (by intro r hr; have := hR r hr; omega)
  · decide
  · norm_num [TernarySupport.weight]
  · decide
  · norm_num [TernarySupport.tops, Finset.ext_iff]
    intro a
    constructor
    · rintro (rfl | rfl) <;> norm_num
    · tauto
  · have h32 : (32:ℕ).factorization 3 = 0 := by decide +kernel
    have h48 : (48:ℕ).factorization 3 = 1 := by decide +kernel
    simp [TernarySupport.spent,h32,h48]

lemma union_balance {p v c : ℕ} {K R : Finset ℕ}
    (hv : 11 ≤ v) (hp : v ≤ p) (hd : Disjoint K R)
    (hc : (∏ r ∈ K,(r+1))*c = 2^(v-11)*2187*(∏ r ∈ K,r))
    (he : (2^p+1)*(∏ r ∈ R,(r+1))=2^(p-v)*c*(∏ r ∈ R,r)) :
    (2^p+1)*(∏ r ∈ K∪R,(r+1))=2^(p-11)*2187*(∏ r ∈ K∪R,r) := by
  rw [prod_union hd,prod_union hd]
  calc
    (2^p+1)*((∏r∈K,(r+1))*(∏r∈R,(r+1))) =
      (∏r∈K,(r+1))*((2^p+1)*(∏r∈R,(r+1))) := by ring
    _ = (∏r∈K,(r+1))*(2^(p-v)*c*(∏r∈R,r)) := by rw [he]
    _ = 2^(p-v)*((∏r∈K,(r+1))*c)*(∏r∈R,r) := by ring
    _ = 2^(p-v)*(2^(v-11)*2187*(∏r∈K,r))*(∏r∈R,r) := by rw [hc]
    _ = 2^((p-v)+(v-11))*2187*((∏r∈K,r)*(∏r∈R,r)) := by rw [pow_add];ring
    _ = _ := by rw [show p-v+(v-11)=p-11 by omega]

lemma bound {K R : Finset ℕ} {v c L p num den H sp : ℕ} {ts : List ℕ}
    (href : SharpCheck.Refuted (BalanceProfile.sharpCfg 11 7 66) (num,den,ts,H,sp))
    (hI : SharpCheck.Inv (K∪R) num den ts H sp)
    (hv : 11 ≤ v) (vp : v ≤ p)
    (hk : ∀ r∈K, r.Prime ∧ 3<r ∧ r<L ∧ r∉({7,17,67,83,331,661}:Finset ℕ))
    (hL : 3<L)
    (hc : (∏r∈K,(r+1))*c=2^(v-11)*2187*(∏r∈K,r))
    (pp : p.Prime) (big : 20000<p) (pm : p%3=2)
    (pr : ∀r∈R, r.Prime ∧ L≤r ∧ r∉({7,17,23,31,47,67,83,331,661}:Finset ℕ))
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*c*(∏r∈R,r)) : p≤2^66 := by
  classical
  by_contra! hpB
  have hd : Disjoint K R := by
    rw [disjoint_left]
    intro r hrK hrR
    have := (hk r hrK).2.2.1
    have := (pr r hrR).2.1
    omega
  have hT : ∀r∈K∪R, r.Prime ∧ 3<r ∧ r∉({7,17,67,83,331,661}:Finset ℕ) := by
    intro r hr
    rcases mem_union.mp hr with hr|hr
    · exact ⟨(hk r hr).1,(hk r hr).2.1,(hk r hr).2.2.2⟩
    · obtain ⟨rp,rs,rb⟩ := pr r hr
      refine ⟨rp,by omega,?_⟩
      simp only [mem_insert,mem_singleton,not_or] at rb ⊢
      tauto
  have E := union_balance hv vp hd hc bal
  have D : BalanceProfile.Data 11 7 (2^66) (K∪R) :=
    BalanceProfile.extract pp (by omega) pm (by omega) hpB hT E
  exact href (K∪R) D (BalanceProfile.sharp_cuts D (by decide)) hI

/-- Conditional adapter only: numerical refutations are explicit hypotheses. -/
theorem adapter
    (h23 : SharpCheck.Refuted (BalanceProfile.sharpCfg 11 7 66) (1152,1081,[47,23],562,2))
    (h31 : SharpCheck.Refuted (BalanceProfile.sharpCfg 11 7 66) (1536,1457,[47,31],106,1)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  refine ⟨2^66,?_⟩
  intro p pp big pm K v c L hc R pr _uniq bal
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hc
  rcases hc with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · apply bound h23 (inv23 (fun r hr => (pr r hr).2.1)) (by decide) (by omega)
      (by norm_num) (by decide) (by norm_num) pp big pm pr bal
  · apply bound h31 (inv31 (fun r hr => (pr r hr).2.1)) (by decide) (by omega)
      (by norm_num) (by decide) (by norm_num) pp big pm pr bal
end FinitePairedAdapter
#print axioms FinitePairedAdapter.adapter
