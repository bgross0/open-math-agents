import FormalConjectures.Wikipedia.PebblingNumberConjecture

/-! # Integer certificates for reaching a pebbling demand

A multiset of oriented edges records move counts. An integral balance
inequality is necessary and sufficient to reach any pointwise demand.
The no-cycle and acyclic-orderability characterizations are classical
(Milans and Clark, The Complexity of Graph Pebbling). This proof schedules
affordable moves directly, and may discard unused moves once the demand
is met.
-/

namespace OMA.PebblingFlow
open PebblingNumberConjecture
variable {V : Type} [DecidableEq V]
abbrev Moves (V : Type) := Multiset (V × V)
def outgoing (F : Moves V) (v : V) := (F.map Prod.fst).count v
def incoming (F : Moves V) (v : V) := (F.map Prod.snd).count v

private theorem counts_cons (e : V×V) (F : Moves V) (v : V) :
    outgoing (e ::ₘ F) v = outgoing F v + (if v=e.1 then 1 else 0) ∧
    incoming (e ::ₘ F) v = incoming F v + (if v=e.2 then 1 else 0) := by
  simp [outgoing,incoming,Multiset.count_cons]

private theorem total_counts [Fintype V] (F : Moves V) :
    (∑ v, outgoing F v)=∑ v, incoming F v := by
  induction F using Multiset.induction_on with
  | empty => simp [outgoing,incoming]
  | cons e F ih => simp only [fun v => (counts_cons e F v).1, fun v => (counts_cons e F v).2,
      Finset.sum_add_distrib,ih]; simp

private theorem prepend {G : SimpleGraph V} {A B C : PebbleDistribution V}
    (step : IsPebblingMove G A B) (path : IsReachable G B C) : IsReachable G A C := by
  obtain ⟨p⟩ := path
  induction p with
  | refl => exact ⟨.step (.refl _) step⟩
  | step _ last ih => obtain ⟨p⟩ := ih; exact ⟨.step p last⟩

/-- The weak inequality permits both leftover pebbles and unused cycles. -/
theorem realize_flow [Fintype V] {G : SimpleGraph V} (D T : V→ℕ) (F : Moves V)
    (edges : ∀ e∈F, G.Adj e.1 e.2)
    (bal : ∀ v, T v+2*outgoing F v ≤ D v+incoming F v) :
    ∃ B, IsReachable G D B ∧ ∀ v, T v≤B v := by
  classical
  by_cases ok : ∀ v, T v≤D v
  · exact ⟨D,.refl _ _,ok⟩
  have ready : ∃ e∈F, 2≤D e.1 := by
    by_contra! dead
    have idle (v : V) (out : 0<outgoing F v) : D v<2 := by
      have hmem : v∈F.map Prod.fst := Multiset.count_pos.mp out
      obtain ⟨e,em,ev⟩ := Multiset.mem_map.mp hmem
      exact ev ▸ dead e em
    have weak (v : V) : outgoing F v ≤ incoming F v := by
      by_cases out : outgoing F v=0
      · simp [out]
      · have := idle v (by omega); have := bal v; omega
    obtain ⟨v,short⟩ := not_forall.mp ok
    have strict : outgoing F v < incoming F v := by have := bal v; omega
    exact (Finset.sum_lt_sum (fun j _=>weak j) ⟨v,Finset.mem_univ _,strict⟩).ne (total_counts F)
  obtain ⟨⟨v,w⟩,em,funded⟩ := ready
  have adj := edges (v,w) em
  have ne : v≠w := adj.ne
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem em
  let D' := fun u => if u=w then D u+1 else if u=v then D u-2 else D u
  have move : IsPebblingMove G D D' := ⟨v,w,funded,adj,rfl⟩
  have bal' (u : V) : T u+2*outgoing R u ≤ D' u+incoming R u := by
    obtain ⟨o,i⟩ := counts_cons (v,w) R u
    have h := bal u
    rw [o,i] at h
    by_cases uw : u=w <;> by_cases uv : u=v <;> simp_all [D'] <;> omega
  obtain ⟨B,path,goal⟩ := realize_flow D' T R
    (fun e he=>edges e (Multiset.mem_cons_of_mem he)) bal'
  exact ⟨B,prepend move path,goal⟩
termination_by F.card
decreasing_by subst_vars; simp_all

/-- Counting the moves on any legal path gives an exact balance. -/
theorem count_path {G : SimpleGraph V} {D B : V→ℕ} (reach : IsReachable G D B) :
    ∃ F : Moves V, (∀ e∈F, G.Adj e.1 e.2) ∧
      ∀ u, B u+2*outgoing F u=D u+incoming F u := by
  obtain ⟨p⟩ := reach
  induction p with
  | refl => exact ⟨0,by simp,by simp [outgoing,incoming]⟩
  | step p h ih =>
    obtain ⟨F,edges,bal⟩ := ih
    obtain ⟨v,w,funded,adj,rfl⟩ := h
    refine ⟨(v,w)::ₘ F,?_,?_⟩
    · intro e em
      rcases Multiset.mem_cons.mp em with rfl|mem
      · exact adj
      · exact edges e mem
    · intro u
      obtain ⟨o,i⟩ := counts_cons (v,w) F u
      rw [o,i]
      have distinct := adj.ne
      by_cases uw : u=w
      · subst u
        have hu := bal w
        simp [distinct.symm]
        omega
      · by_cases uv : u=v
        · subst u
          have hu := bal v
          simp [distinct]
          omega
        · simpa [uw,uv] using bal u


theorem reachable_demand_iff [Fintype V] {G : SimpleGraph V} (D T : V→ℕ) :
    (∃ B, IsReachable G D B ∧ ∀ v, T v≤B v) ↔
      ∃ F : Moves V, (∀ e∈F, G.Adj e.1 e.2) ∧
        ∀ v, T v+2*outgoing F v≤D v+incoming F v := by
  constructor
  · rintro ⟨B,path,atLeast⟩
    obtain ⟨F,edges,bal⟩ := count_path path
    exact ⟨F,edges,fun v => by have := bal v; have := atLeast v; omega⟩
  · rintro ⟨F,edges,bal⟩
    exact realize_flow D T F edges bal

end OMA.PebblingFlow
