import CubicDelivery

/-! # Expansion of a cube strategy into single legal pebbling moves

Configurations are multisets of subsets of the coordinate set. A single
cube move removes two copies of a vertex and inserts one copy of a vertex
obtained by deleting a coordinate. These moves form a subset of the legal
moves of the undirected hypercube.
-/
namespace OMA.CubicWeights
open Finset
abbrev Pile := Multiset (Finset ℕ)
def pile (I : Finset ℕ) (D : Config) : Pile :=
  ∑ s ∈ I.powerset, Multiset.replicate (D s) s

inductive Move (I : Finset ℕ) : Pile → Pile → Prop
| step (R : Pile) {s i} (hi : i∈I) (mem : i∈s) :
    Move I (s ::ₘ s ::ₘ R) (s.erase i ::ₘ R)
abbrev Steps (I : Finset ℕ) := Relation.ReflTransGen (Move I)

private theorem add_right {I : Finset ℕ} {A B : Pile} (p : Steps I A B) (C : Pile) :
    Steps I (A+C) (B+C) := by
  induction p with
  | refl => exact .refl
  | tail _ last ih =>
    cases last with
    | step R hi mem => exact ih.tail (by simpa using Move.step (R+C) hi mem)

private theorem parallel {I : Finset ℕ} {A B C D : Pile} (p : Steps I A B)
    (q : Steps I C D) : Steps I (A+C) (B+D) :=
  (add_right p C).trans (by simpa only [add_comm B] using add_right q B)

private theorem enlarge {I J : Finset ℕ} {A B : Pile} (sub : I⊆J) (p : Steps I A B) :
    Steps J A B := by
  induction p with
  | refl => exact .refl
  | tail _ last ih => cases last with | step R hi mem => exact ih.tail (.step R (sub hi) mem)

private theorem lift_steps {J : Finset ℕ} {i : ℕ} {A B : Pile} (fresh : i∉J)
    (p : Steps J A B) : Steps (insert i J) (A.map (insert i)) (B.map (insert i)) := by
  induction p with
  | refl => exact .refl
  | tail _ last ih =>
    cases last with
    | @step R s j hj mem =>
      have ne : j≠i := fun eq=>fresh (eq ▸ hj)
      apply ih.tail
      simpa [Finset.erase_insert_of_ne ne.symm, Multiset.map_cons] using
        Move.step (R.map (insert i)) (mem_insert_of_mem hj : j∈insert i J)
          (mem_insert_of_mem mem : j∈insert i s)

private theorem pile_split {J : Finset ℕ} {i : ℕ} (fresh : i∉J) (D : Config) :
    pile (insert i J) D=pile J D + (pile J (upper i D)).map (insert i) := by
  unfold pile upper
  rw [sum_powerset_insert fresh]
  congr 1
  induction J.powerset using Finset.induction_on with
  | empty => simp
  | insert v S hv ih => simp [sum_insert hv,Multiset.map_add,ih]

private theorem pile_add (I : Finset ℕ) (A B : Config) :
    pile I (fun s=>A s+B s)=pile I A+pile I B := by
  simp [pile,Multiset.replicate_add,sum_add_distrib]

private theorem two_for_one {I s : Finset ℕ} {i : ℕ} (coord : i∈I) (fresh : i∉s) (k : ℕ) :
    Steps I (Multiset.replicate (2*k) (insert i s)) (Multiset.replicate k s) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    let R := Multiset.replicate (2*k) (insert i s)
    have one := Move.step R coord (mem_insert_self i s)
    have path : Steps I ((insert i s)::ₘ (insert i s)::ₘ R) (s::ₘ R) :=
      .single (by simpa [fresh] using one)
    have last := add_right ih ({s} : Pile)
    simp only [add_comm _ ({s} : Pile),Multiset.singleton_add] at last
    simpa [Nat.mul_succ,Multiset.replicate_succ,R] using path.trans (by simpa [R] using last)

private theorem transfer_pairs {I s : Finset ℕ} {i : ℕ} (coord : i∈I) (fresh : i∉s)
    {n k : ℕ} (ok : 2*k≤n) :
    Steps I (Multiset.replicate n (insert i s))
      (Multiset.replicate k s+Multiset.replicate (n-2*k) (insert i s)) := by
  have p := add_right (two_for_one coord fresh k) (Multiset.replicate (n-2*k) (insert i s))
  rwa [←Multiset.replicate_add, Nat.add_sub_of_le ok] at p

private theorem batch {J : Finset ℕ} {i : ℕ} (fresh : i∉J) (D X : Config)
    (ok : ∀ s∈J.powerset, 2*X s≤upper i D s) :
    Steps (insert i J) (pile (insert i J) D)
      (pile J (fun s=>D s+X s)+(pile J (fun s=>upper i D s-2*X s)).map (insert i)) := by
  let U := upper i D
  have all (S : Finset (Finset ℕ)) (sub : S⊆J.powerset) :
      Steps (insert i J) ((∑ s∈S, Multiset.replicate (U s) s).map (insert i))
        ((∑ s∈S, Multiset.replicate (X s) s) +
          (∑ s∈S, Multiset.replicate (U s-2*X s) s).map (insert i)) := by
    induction S using Finset.induction_on with
    | empty => simp; exact .refl
    | insert s S hs ih =>
      have sm := sub (mem_insert_self s S)
      have ni : i∉s := fun hi=>fresh (mem_powerset.mp sm hi)
      have tail := ih (fun v hv=>sub (mem_insert_of_mem hv))
      have pair := transfer_pairs (mem_insert_self i J) ni (ok s sm)
      have p := parallel pair tail
      simpa [sum_insert hs,Multiset.map_add,add_assoc,add_comm,add_left_comm,U] using p
  rw [pile_split fresh,pile_add]
  have p := add_right (all J.powerset (Subset.rfl)) (pile J D)
  simpa only [pile,add_comm,add_left_comm,add_assoc,U] using p

/-- Every strategy produces its promised number of pebbles at the origin
through actual single moves toward the origin. -/
theorem Delivers.sound {I D k} (h : Delivers I D k) :
    ∃ B : Pile, Steps I (pile I D) B ∧ k≤B.count ∅ := by
  induction h with
  | @here I D k hk =>
    refine ⟨pile I D,.refl,hk.trans ?_⟩
    have mem : ∅∈I.powerset := mem_powerset.mpr (empty_subset I)
    unfold pile
    rw [←add_sum_erase _ _ mem,Multiset.count_add]
    simp
  | @split J i D fresh X funded a b k bot top enough ih1 ih2 =>
    obtain ⟨B,bp,bc⟩ := ih1
    obtain ⟨C,cp,cc⟩ := ih2
    have both := parallel (enlarge (subset_insert i J) bp) (lift_steps fresh cp)
    have front := (batch fresh D X funded).trans both
    let atOrigin := Multiset.replicate (C.count ∅) (∅ : Finset ℕ)
    let rest := C-atOrigin
    have sub : atOrigin ≤ C := Multiset.le_count_iff_replicate_le.mp (le_refl _)
    have splitC : C=atOrigin+rest := (add_tsub_cancel_of_le sub).symm
    have pay := transfer_pairs (mem_insert_self i J) (notMem_empty i) (n:=C.count ∅)
      (k:=b/2) (by omega)
    have move := add_right pay (B + rest.map (insert i))
    let E : Pile := Multiset.replicate (b/2) ∅ +
      Multiset.replicate (C.count ∅-2*(b/2)) (insert i ∅) + (B+rest.map (insert i))
    have eqn : B+C.map (insert i)=Multiset.replicate (C.count ∅) (insert i ∅)+(B+rest.map (insert i)) := calc
      _ = B+(atOrigin+rest).map (insert i) := congrArg (fun z:Pile=>B+z.map (insert i)) splitC
      _ = _ := by simp only [atOrigin,Multiset.map_add,Multiset.map_replicate]; ac_rfl
    refine ⟨E,front.trans (eqn ▸ move),?_⟩
    simp only [E,Multiset.count_add,Multiset.count_replicate_self]
    omega

end OMA.CubicWeights
