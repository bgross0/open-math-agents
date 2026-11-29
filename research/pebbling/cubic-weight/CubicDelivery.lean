import CubicWeights

/-! # Constructive one- and two-pebble strategies on cubes

This is a proof of Chung's Theorem 2(i,ii) in terms of moves across cube
facets. A split transfers selected disjoint pairs to the near facet,
solves independently in both facets and transfers pairs at the far origin.
-/
namespace OMA.CubicWeights
open Finset

def mass (I : Finset ℕ) (D : Config) : ℕ := ∑ s ∈ I.powerset, D s
def upper (i : ℕ) (D : Config) : Config := fun s => D (insert i s)

inductive Delivers : Finset ℕ → Config → ℕ → Prop
| here {I D k} : k ≤ D ∅ → Delivers I D k
| split {J i D} (fresh : i∉J) (X : Config)
    (funded : ∀ s∈J.powerset, 2*X s ≤ upper i D s) {a b k : ℕ}
    (bottom : Delivers J (fun s=>D s+X s) a)
    (top : Delivers J (fun s=>upper i D s-2*X s) b)
    (enough : k ≤ a+b/2) : Delivers (insert i J) D k

private theorem take_amount (S : Finset (Finset ℕ)) (f : Config) {k : ℕ}
    (h : k ≤ ∑ s∈S,f s) : ∃ X : Config, (∀ s, X s ≤ f s) ∧ (∑ s∈S,X s)=k := by
  induction S using Finset.induction_on generalizing k with
  | empty => exact ⟨fun _=>0,by simp,by simpa [eq_comm] using h⟩
  | @insert v S fresh ih =>
    rw [sum_insert fresh] at h
    let j := min k (f v)
    obtain ⟨X,le,sum⟩ := ih (k:=k-j) (by dsimp [j]; omega)
    refine ⟨fun s=>if s=v then j else X s,?_,?_⟩
    · intro s; dsimp only; split <;> rename_i eq
      · subst s; exact min_le_right _ _
      · exact le s
    · rw [sum_insert fresh,if_pos rfl]
      have remove : (∑ s∈S, if s=v then j else X s)=∑ s∈S,X s :=
        sum_congr rfl (fun s sm=>if_neg (show s≠v from fun e=>fresh (e ▸ sm)))
      rw [remove,sum]; dsimp [j]; omega

private theorem mass_split {i : ℕ} {J : Finset ℕ} (hi : i∉J) (D : Config) :
    mass (insert i J) D = mass J D + mass J (upper i D) := by
  simp [mass,upper,sum_powerset_insert hi]
private theorem budget_split {i : ℕ} {J : Finset ℕ} (hi : i∉J) (D : Config) :
    budget (insert i J) D = budget J D + budget J (upper i D) := by
  simp [budget,upper,sum_powerset_insert hi]
private theorem floor_plus_budget (J : Finset ℕ) (D : Config) :
    mass J (fun s => D s/2)+budget J D = mass J D := by
  unfold mass budget
  rw [←sum_add_distrib]; exact sum_congr rfl (fun _ _=> by omega)

private theorem budget_le_mass (J : Finset ℕ) (D : Config) : budget J D ≤ mass J D := by
  have := floor_plus_budget J D; omega
private theorem budget_le_floor_add (J : Finset ℕ) (D : Config) :
    budget J D ≤ mass J (fun s=>D s/2)+2^J.card := by
  unfold budget mass
  have h := sum_le_sum (s:=J.powerset) (f:=fun s=>(D s+1)/2) (g:=fun s=>D s/2+1) (fun s _=>by omega)
  simpa [sum_add_distrib] using h
private theorem after_transfer {i : ℕ} {J : Finset ℕ} {D X : Config}
    (ok : ∀ s∈J.powerset, 2*X s ≤ upper i D s) :
    mass J (fun s=>D s+X s)=mass J D+mass J X ∧
    budget J (fun s=>upper i D s-2*X s)+mass J X=budget J (upper i D) := by
  constructor
  · simp [mass,sum_add_distrib]
  · unfold budget mass
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun s sm=>by dsimp only; have := ok s sm; omega)

theorem chung (I : Finset ℕ) (D : Config) :
    (2^I.card ≤ mass I D → Delivers I D 1) ∧
    (2^I.card<budget I D → Delivers I D 2) := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    simp [mass,budget] at *
    exact ⟨fun h=>.here h,fun h=>.here (by omega)⟩
  | @insert i J fresh ih =>
    let m := 2^J.card
    let U := upper i D
    have hm : 2^(insert i J).card=2*m := by simp [fresh,m,pow_succ,Nat.mul_comm]
    have total := mass_split fresh D
    have cap := budget_split fresh D
    change mass (insert i J) D = mass J D + mass J U at total
    change budget (insert i J) D = budget J D + budget J U at cap
    have zero : ∀ s ∈ J.powerset, 2*(fun _ : Finset ℕ=>0) s ≤ U s := by simp
    have halves := floor_plus_budget J U
    have rounding := budget_le_floor_add J U
    change budget J U  ≤  mass J (fun s=>U s/2)+m at rounding
    have pick (t : ℕ) (h : t ≤ mass J (fun s=>U s/2)) :
        ∃ X : Config, (∀ s∈J.powerset, 2*X s ≤ U s) ∧ mass J X=t := by
      obtain ⟨X,le,sum⟩ := take_amount J.powerset (fun s=>U s/2) h
      exact ⟨X,fun s _=> by have := le s; omega,sum⟩
    constructor
    · intro big
      by_cases l : m ≤ mass J D
      · apply Delivers.split fresh (fun _=>0) zero (a:=1) (b:=0)
        · simpa using (ih D).1 l
        · exact .here (Nat.zero_le _)
        · decide
      · by_cases u : m<budget J U
        · apply Delivers.split fresh (fun _=>0) zero (a:=0) (b:=2)
          · exact .here (Nat.zero_le _)
          · simpa using (ih U).2 u
          · decide
        · obtain ⟨X,paid,picked⟩ := pick (m-mass J D) (by omega)
          have tx := (after_transfer (i:=i) (D:=D) paid).1
          apply Delivers.split fresh X paid (a:=1) (b:=0)
          · apply (ih _).1; change m ≤ _; omega
          · exact .here (Nat.zero_le _)
          · decide
    · intro big
      by_cases l : m<budget J D
      · apply Delivers.split fresh (fun _=>0) zero (a:=2) (b:=0)
        · simpa using (ih D).2 l
        · exact .here (Nat.zero_le _)
        · decide
      · have bdm := budget_le_mass J D
        let t := m-mass J D
        obtain ⟨X,paid,picked⟩ := pick t (by dsimp [t]; omega)
        obtain ⟨tx,remnant⟩ := after_transfer (i:=i) (D:=D) paid
        apply Delivers.split fresh X paid (a:=1) (b:=2)
        · apply (ih _).1
          change m ≤ _
          dsimp [t] at picked
          omega
        · apply (ih _).2
          change m<_
          change _+mass J X=budget J U at remnant
          dsimp [t] at picked
          omega
        · decide

/-- A weighted excess always gives a two-pebble delivery strategy. -/
theorem weighted_delivery (I : Finset ℕ) (D : Config)
    (excess : weight I (fun _=>1) < weight I D) : Delivers I D 2 := by
  by_contra bad
  apply (not_lt_of_ge (inductive_bound (fun J E=>¬Delivers J E 2) ?_ ?_ ?_ I D bad)) excess
  · intro J E h
    by_contra! big
    exact h (.here big)
  · intro J E h
    by_contra! big
    exact h ((chung J E).2 big)
  · intro J E h i mem folded
    apply h
    have paid (s : Finset ℕ) (_ : s∈(J.erase i).powerset) :
        2*(upper i E s/2) ≤ upper i E s := by omega
    have final := Delivers.split (D:=E) (notMem_erase i J) (fun s=>upper i E s/2)
      paid (a:=2) (b:=0) (k:=2) folded (.here (Nat.zero_le _)) (by decide)
    simpa only [insert_erase mem] using final

end OMA.CubicWeights
