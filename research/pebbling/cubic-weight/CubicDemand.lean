import PendantCube

/-! # Sharp thresholds for multiple target pebbles

The proof of the one-pebble pendant conjecture supplies a monotone cube
delivery of two pebbles to the attachment vertex. As in the proof of
Lemma 5 of Alcón, Gutierrez and Hurlbert, “Pebbling in semi-2-trees”
(https://doi.org/10.1016/j.disc.2017.02.011), the starting pebbles used
by one monotone delivery have dyadic potential one. Their reciprocal-distance
weight is at most 2^m/(m+1). Repeated extraction bounds the weight needed
for each additional pebble at the attachment vertex.
-/
namespace OMA.CubicWeights
open Finset PebblingNumberConjecture

private theorem frame {I : Finset ℕ} {A B : Pile} (p : Steps I A B) (C : Pile) :
    Steps I (A+C) (B+C) := by
  induction p with
  | refl => exact .refl
  | tail _ last ih => cases last with
    | step R hi mem => exact ih.tail (by simpa using Move.step (R+C) hi mem)

theorem trace_subpile {I : Finset ℕ} {A B : Pile} (path : Steps I A B) {T : Pile} (le : T ≤ B) :
    ∃ X ≤ A, Steps I X T := by
  induction path generalizing T with
  | refl => exact ⟨T,le,.refl⟩
  | tail _ last ih =>
    cases last with
    | @step R s i hi mem =>
      let w := s.erase i
      change T ≤ w::ₘR at le
      by_cases keep : T ≤ R
      · exact ih (keep.trans ((Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)))
      · have wm : w∈T := by
          by_contra absent
          exact keep ((Multiset.le_cons_of_notMem absent).mp le)
        have t := Multiset.erase_le_iff_le_cons.mpr le
        obtain ⟨X,xle,p⟩ := ih (Multiset.cons_le_cons s (Multiset.cons_le_cons s t))
        refine ⟨X,xle,?_⟩
        have step := Move.step (T.erase w) hi mem
        have last : Move I (s::ₘs::ₘT.erase w) T := by
          change Move I _ (w::ₘT.erase w) at step
          rwa [Multiset.cons_erase wm] at step
        exact p.tail last

def cubeCost (m : ℕ) : ℚ := 2^m/(m+1)
def dyad (s : Finset ℕ) : ℚ := 1/2^s.card
def reciprocal (s : Finset ℕ) : ℚ := 1/(s.card+1)
def value (f : Finset ℕ → ℚ) (A : Pile) : ℚ := (A.map f).sum
def supported (I : Finset ℕ) (A : Pile) := ∀ s∈A, s⊆I

private theorem value_add (f : Finset ℕ→ℚ) (A B : Pile) :
    value f (A+B)=value f A+value f B := by simp [value,Multiset.map_add]

private theorem dyad_conserved {I : Finset ℕ} {A B : Pile} (p : Steps I A B) :
    value dyad A=value dyad B := by
  induction p with
  | refl => rfl
  | tail _ last ih =>
    rw [ih]
    cases last with
    | @step R s i hi mem =>
      have eqn : s.card=(s.erase i).card+1 := by
        have := card_pos.mpr (show s.Nonempty from ⟨i,mem⟩)
        rw [card_erase_of_mem mem]; omega
      simp only [value,Multiset.map_cons,Multiset.sum_cons,dyad,eqn,pow_succ]
      ring

private theorem cost_monotone : Monotone cubeCost := by
  apply monotone_nat_of_le_succ
  intro m
  unfold cubeCost
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
  nlinarith only [mul_nonneg (show 0 ≤ (2:ℚ)^m by positivity) (show 0 ≤ (m:ℚ) by positivity)]

private theorem price (I : Finset ℕ) (A : Pile) (supp : supported I A) :
    value reciprocal A ≤ cubeCost I.card*value dyad A := by
  induction A using Multiset.induction_on with
  | empty => simp [value]
  | cons s A ih =>
    have smaller := ih (fun j hj=>supp j (Multiset.mem_cons_of_mem hj))
    have le := cost_monotone (card_le_card (supp s (Multiset.mem_cons_self _ _)))
    have vertex : reciprocal s ≤ cubeCost I.card*dyad s := by
      change 1/(s.card+1:ℚ) ≤ cubeCost I.card*(1/2^s.card)
      calc _ = cubeCost s.card / 2^s.card := by unfold cubeCost; field_simp
        _ ≤ cubeCost I.card/2^s.card := div_le_div_of_nonneg_right le (by positivity)
        _ = _ := by ring
    simpa only [value,Multiset.map_cons,Multiset.sum_cons,mul_add] using add_le_add vertex smaller

theorem value_pile (I : Finset ℕ) (D : Config) :
    value reciprocal (pile I D)=weight I D := by
  have aux (S : Finset (Finset ℕ)) : value reciprocal (∑ s∈S,Multiset.replicate (D s) s)=
      ∑ s∈S, (D s:ℚ)/(s.card+1) := by
    induction S using Finset.induction_on with
    | empty => simp [value]
    | insert s S ne ih =>
      rw [sum_insert ne,sum_insert ne,value_add,ih]
      simp [value,reciprocal,div_eq_mul_inv]
  exact aux I.powerset

private theorem pile_count (I : Finset ℕ) (A : Pile) (supp : supported I A) :
    pile I (fun s=>A.count s)=A := by
  ext s
  unfold pile
  rw [Multiset.count_sum']
  by_cases sm : s∈I.powerset
  · rw [sum_eq_single s]
    · simp
    · intro j _ ne; simp [Multiset.count_replicate,ne]
    · exact fun h=>(h sm).elim
  · have abs : s∉A := fun h=>sm (mem_powerset.mpr (supp s h))
    apply Eq.trans _ (Multiset.count_eq_zero.mpr abs).symm
    exact sum_eq_zero (fun j jm=>by
      have ne : j≠s := fun e=>sm (e ▸ jm)
      simp [Multiset.count_replicate,ne])

private theorem base_pile (I : Finset ℕ) (A : Pile) (supp : supported I A)
    (large : weight I (fun _=>1)<value reciprocal A) :
    ∃ B : Pile, Steps I A B ∧ 2 ≤ B.count ∅ := by
  rw [←pile_count I A supp] at large ⊢
  rw [value_pile] at large
  exact (weighted_delivery I _ large).sound

/-- At the origin of an m-cube, every additional pebble beyond the first
two costs at most 2^m/(m+1) in reciprocal-distance weight. -/
theorem extra_pebbles (I : Finset ℕ) (j : ℕ) (A : Pile) (supp : supported I A)
    (large : weight I (fun _=>1)+j*cubeCost I.card < value reciprocal A) :
    ∃ B : Pile, Steps I A B ∧ j+2 ≤ B.count ∅ := by
  induction j generalizing A with
  | zero => exact base_pile I A supp (by simpa using large)
  | succ j ih =>
    have positive : 0 ≤ cubeCost I.card := by unfold cubeCost; positivity
    have ge : 0 ≤ ((j+1:ℕ):ℚ)*cubeCost I.card := by positivity
    obtain ⟨B,p,bc⟩ := base_pile I A supp (by linarith)
    have one : ({∅}:Pile) ≤ B := Multiset.le_count_iff_replicate_le.mp (by simpa using (show 1 ≤ B.count ∅ by omega))
    obtain ⟨X,xle,deliver⟩ := trace_subpile p one
    have Xs : supported I X := fun s m=>supp s (Multiset.mem_of_le xle m)
    have pot := dyad_conserved deliver
    have cost := price I X Xs
    simp [value,dyad] at pot
    change value dyad X=1 at pot
    rw [pot,mul_one] at cost
    let R := A-X
    have eqn : X+R=A := add_tsub_cancel_of_le xle
    have suppR : supported I R := fun s m=>supp s (Multiset.mem_of_le (tsub_le_self : R ≤ A) m)
    have rem : weight I (fun _=>1)+j*cubeCost I.card<value reciprocal R := by
      rw [←eqn,value_add] at large
      push_cast at large
      linarith only [large,cost]
    obtain ⟨C,path,cc⟩ := ih R suppR rem
    have start := frame deliver R
    have finish := frame path ({∅}:Pile)
    rw [eqn] at start
    refine ⟨({∅}:Pile)+C,start.trans (by simpa only [add_comm _ ({∅}:Pile)] using finish),?_⟩
    simp; omega

end OMA.CubicWeights
