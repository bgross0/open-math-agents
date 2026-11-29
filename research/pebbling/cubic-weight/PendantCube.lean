import CubicMoves
import FormalConjectures.Wikipedia.PebblingNumberConjecture

/-! # The reciprocal-distance weight conjecture for a pendant-rooted cube

Yang, Yerger and Zhou, “Lollipop and cubic weight functions for graph
pebbling”, Conjecture 2. On the cube of subsets of a finite coordinate set
I, the vertex S has distance |S|+1 from the leaf attached to ∅. The leaf
has weight zero. By translating bit labels, any attachment point may be
chosen as the origin. The formal result uses the upstream legal pebbling
relation. The proof includes Chung's odd two-pebble bound.
-/
namespace OMA.CubicWeights
open Finset PebblingNumberConjecture

abbrev Vertex (I : Finset ℕ) := Option {s : Finset ℕ // s ∈ I.powerset}

def label (I s : Finset ℕ) : Vertex I := some ⟨s∩I, mem_powerset.mpr inter_subset_right⟩

def toward (I : Finset ℕ) : Vertex I → Vertex I → Prop
  | some s, some t => ∃ i∈s.val, t.val=s.val.erase i
  | some s, none => s.val=∅
  | _, _ => False

def pendant (I : Finset ℕ) : SimpleGraph (Vertex I) := SimpleGraph.fromRel (toward I)

private theorem cube_adj {I s : Finset ℕ} {i : ℕ} (hi : i∈I) (hs : i∈s) :
    (pendant I).Adj (label I s) (label I (s.erase i)) := by
  have contain : i∈s∩I := mem_inter.mpr ⟨hs,hi⟩
  have eqn : s.erase i∩I=(s∩I).erase i := by ext; simp
  refine ⟨?_,Or.inl ⟨i,contain,eqn⟩⟩
  intro eq
  have same : s∩I=s.erase i∩I := congrArg Subtype.val (Option.some.inj eq)
  rw [same,eqn] at contain
  exact notMem_erase i (s∩I) contain

private theorem leaf_adj (I : Finset ℕ) : (pendant I).Adj (label I ∅) none :=
  ⟨by simp [label],Or.inl (by simp [toward,label])⟩

private theorem counts_step {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {v w : V} (adj : G.Adj v w) (A : Multiset V) :
    IsPebblingMove G (fun u=>(v::ₘv::ₘA).count u) (fun u=>(w::ₘA).count u) := by
  refine ⟨v,w,by simp,adj,?_⟩
  funext u
  by_cases uv : u=v
  · subst u; simp [adj.ne]
  · by_cases uw : u=w
    · subst u; simp [uv]
    · simp [uv,uw]

def placed (I : Finset ℕ) (A : Pile) : PebbleDistribution (Vertex I) :=
  fun v=>(A.map (label I)).count v

private theorem actual_path {I : Finset ℕ} {A B : Pile} (p : Steps I A B) :
    IsReachable (pendant I) (placed I A) (placed I B) := by
  induction p with
  | refl => exact .refl _ _
  | tail _ last ih =>
    obtain ⟨path⟩ := ih
    cases last with
    | step R hi mem =>
      refine ⟨.step path ?_⟩
      unfold placed
      simpa only [Multiset.map_cons] using counts_step (cube_adj hi mem) (R.map (label I))

private theorem placed_pile (I : Finset ℕ) (P : PebbleDistribution (Vertex I)) (empty : P none=0) :
    placed I (pile I (fun s=>P (label I s)))=P := by
  funext v
  unfold placed pile
  have map_sum (S : Finset (Finset ℕ)) :
      (∑ s∈S, Multiset.replicate (P (label I s)) s).map (label I) =
        ∑ s∈S, Multiset.replicate (P (label I s)) (label I s) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert s S sm ih => simp [sum_insert sm,Multiset.map_add,ih]
  rw [map_sum,Multiset.count_sum']
  cases v with
  | none => simp [label,Multiset.count_replicate,empty]
  | some v =>
    have hv := mem_powerset.mp v.property
    have lv : label I v.val=some v := by simp [label,inter_eq_left.mpr hv]
    rw [sum_eq_single v.val]
    · simp [lv]
    · intro s sm ne
      have sv : label I s ≠ some v := by
        intro eq
        apply ne
        simpa only [label,inter_eq_left.mpr (mem_powerset.mp sm)] using congrArg Subtype.val (Option.some.inj eq)
      simp [Multiset.count_replicate,sv]
    · exact fun no=>False.elim (no v.property)

/-- Conjecture 2 for all finite coordinate sets and all configurations.
Any distribution from which the pendant leaf is unreachable has at most
the reciprocal-distance weight of the all-ones distribution. -/
theorem reciprocal_weight_valid (I : Finset ℕ) (P : PebbleDistribution (Vertex I))
    (unsolved : ¬∃ B, IsReachable (pendant I) P B ∧ 1≤B none) :
    weight I (fun s=>P (label I s)) ≤ weight I (fun _=>1) := by
  by_contra! excess
  have empty : P none=0 := by
    by_contra! ne
    exact unsolved ⟨P,.refl _ _,by omega⟩
  obtain ⟨B,path,two⟩ := (weighted_delivery I _ excess).sound
  have reachable := actual_path path
  rw [placed_pile I P empty] at reachable
  have sub : Multiset.replicate 2 (∅:Finset ℕ) ≤ B := Multiset.le_count_iff_replicate_le.mp two
  have mapped := Multiset.map_le_map (f:=label I) sub
  rw [Multiset.map_replicate,←Multiset.le_count_iff_replicate_le] at mapped
  obtain ⟨p⟩ := reachable
  have move := IsPebblingMove.refl (pendant I) (placed I B) mapped (leaf_adj I)
  exact unsolved ⟨_,⟨.step p move⟩,by simp⟩


private def height {I : Finset ℕ} : Vertex I → ℕ
  | none => 0
  | some s => s.val.card+1

private theorem toward_height {I : Finset ℕ} {x y : Vertex I} (h : toward I x y) :
    height x=height y+1 := by
  cases x with
  | none => cases y <;> cases h
  | some s =>
    cases y with
    | none =>
      change s.val=∅ at h
      simp [height,h]
    | some t =>
      obtain ⟨i,hi,eq⟩ := h
      have nz : 0 < s.val.card := card_pos.mpr ⟨i,hi⟩
      simp [height,eq,card_erase_of_mem hi]
      omega

private theorem walk_bound {I : Finset ℕ} {x y : Vertex I} (p : (pendant I).Walk x y) :
    height x ≤ p.length+height y := by
  induction p with
  | nil => simp
  | cons adj _ ih =>
    have step : height _ ≤ height _+1 := (show height _ ≤ height _+1 from
      adj.2.elim (fun h=>le_of_eq (toward_height h))
        (fun h=>by have := toward_height h; omega))
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem short_walk (I s : Finset ℕ) (sub : s⊆I) :
    ∃ p : (pendant I).Walk (label I s) none, p.length=s.card+1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨(leaf_adj I).toWalk,rfl⟩
  | insert i s fresh ih =>
    obtain ⟨p,len⟩ := ih ((subset_insert i s).trans sub)
    have adj := cube_adj (I:=I) (sub (mem_insert_self i s)) (mem_insert_self i s)
    rw [erase_insert fresh] at adj
    exact ⟨.cons adj p,by simp [len,fresh]⟩

/-- The coordinate-size expression in the weight is the actual graph
distance to the pendant leaf. -/
theorem distance_to_leaf {I s : Finset ℕ} (sub : s⊆I) :
    (pendant I).dist (label I s) none=s.card+1 := by
  obtain ⟨p,len⟩ := short_walk I s sub
  have hr : (pendant I).Reachable (label I s) none := ⟨p⟩
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  apply Nat.le_antisymm (len ▸ (pendant I).dist_le p)
  rw [←hq]
  simpa [height,label,inter_eq_left.mpr sub] using walk_bound q

/-- The exact reciprocal graph-distance inequality, stated using the
shortest-path distance and genuine legal pebbling reachability. -/
theorem yang_yerger_zhou_conjecture_two (I : Finset ℕ) (P : PebbleDistribution (Vertex I))
    (unsolved : ¬∃ B, IsReachable (pendant I) P B ∧ 1≤B none) :
    (∑ s∈I.powerset, (P (label I s):ℚ)/(pendant I).dist (label I s) none)
      ≤ ∑ s∈I.powerset, (1:ℚ)/(pendant I).dist (label I s) none := by
  have first (f : Config) : (∑ s∈I.powerset, (f s:ℚ)/(pendant I).dist (label I s) none)=weight I f := by
    apply sum_congr rfl
    intro s hs
    rw [distance_to_leaf (mem_powerset.mp hs)]
    simp
  simpa only [←first,Nat.cast_one] using reciprocal_weight_valid I P unsolved

end OMA.CubicWeights
