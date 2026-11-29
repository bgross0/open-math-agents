import Mathlib

/-! # The facet sum for reciprocal-distance pebbling weights

Cube vertices are subsets of the coordinate set I. The origin is empty.
The weight of S in the cube with a pendant root at the origin is 1/(|S|+1).
-/
namespace OMA.CubicWeights
open Finset
abbrev Config := Finset ℕ → ℕ

def weight (I : Finset ℕ) (D : Config) : ℚ :=
  ∑ s ∈ I.powerset, (D s : ℚ)/(s.card+1)

def foldFace (i : ℕ) (D : Config) : Config := fun s => D s+D (insert i s)/2
def budget (I : Finset ℕ) (D : Config) : ℕ := ∑ s ∈ I.powerset, (D s+1)/2

private theorem split {i : ℕ} {I : Finset ℕ} (hi : i∈I) (D : Config) :
    weight (I.erase i) (foldFace i D) =
      ∑ s ∈ I.powerset, if i∈s then ((D s/2:ℕ):ℚ)/s.card else (D s:ℚ)/(s.card+1) := by
  let J := I.erase i
  have ni : i∉J := notMem_erase i I
  have eqn : I=insert i J := (insert_erase hi).symm
  change weight J (foldFace i D)=_
  rw [eqn,sum_powerset_insert ni]
  unfold weight foldFace
  simp only [Nat.cast_add,add_div,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro s hs
    simp [show i∉s from fun h => ni (mem_powerset.mp hs h)]
  · apply sum_congr rfl
    intro s hs
    simp [show i∉s from fun h => ni (mem_powerset.mp hs h)]

private theorem vertexSum {I s : Finset ℕ} (hs : s⊆I) (D : Config) (h0 : D ∅≤1) :
    (∑ i ∈ I, if i∈s then ((D s/2:ℕ):ℚ)/s.card else (D s:ℚ)/(s.card+1)) +
      (((D s+1)/2:ℕ):ℚ) = (I.card+1)*(D s:ℚ)/(s.card+1) := by
  have inner : I.filter (fun i => i∈s) = s := by ext; simp; tauto
  have outer : I.filter (fun i => i∉s) = I \ s := by ext; simp
  rw [sum_ite]
  simp only [inner,outer,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs]
  rw [Nat.cast_sub (card_le_card hs)]
  by_cases empty : s=∅
  · subst s
    have c : (D ∅+1)/2=D ∅ := by omega
    simp [c]; ring
  · have nz : (s.card:ℚ)≠0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr empty)
    have nz' : (s.card:ℚ)+1≠0 := by positivity
    have halves : ((D s/2:ℕ):ℚ)+(((D s+1)/2:ℕ):ℚ)=D s := by
      exact_mod_cast (by omega : D s/2+(D s+1)/2=D s)
    rw [←halves]
    field_simp
    ring

/-- Summing over coordinate folds gives the weighted mass up to the
sum of the rounded-up halves of the pile sizes. -/
theorem facet_identity (I : Finset ℕ) (D : Config) (h0 : D ∅≤1) :
    (∑ i ∈ I, weight (I.erase i) (foldFace i D)) + budget I D =
      (I.card+1)*weight I D := by
  rw [sum_congr rfl (fun i hi => split hi D),sum_comm]
  unfold budget weight
  rw [Nat.cast_sum,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [←mul_div_assoc]
  exact vertexSum (mem_powerset.mp hs) D h0

/-- The facet identity and the odd two-pebble bound imply the published
weight inequality in every dimension. Bad represents configurations from
which two pebbles cannot be placed at the cube origin. -/
theorem inductive_bound (Bad : Finset ℕ → Config → Prop)
    (atOrigin : ∀ I D, Bad I D → D ∅≤1)
    (oddBound : ∀ I D, Bad I D → budget I D≤2^I.card)
    (closed : ∀ I D, Bad I D → ∀ i∈I, Bad (I.erase i) (foldFace i D)) :
    ∀ I D, Bad I D → weight I D ≤ weight I (fun _=>1) := by
  intro I₀
  refine Finset.strongInductionOn I₀ ?_
  intro I ih D bad
  have h := facet_identity I D (atOrigin I D bad)
  have ones := facet_identity I (fun _=>1) (by decide)
  have b : (budget I D:ℚ) ≤ 2^I.card := by exact_mod_cast oddBound I D bad
  have f (i : ℕ) : foldFace i (fun _=>1) = fun _=>1 := by funext s; simp [foldFace]
  have b1 : budget I (fun _=>1) = 2^I.card := by simp [budget]
  simp only [f,b1,Nat.cast_pow,Nat.cast_ofNat] at ones
  have le := sum_le_sum (s:=I) (fun i hi => ih (I.erase i) (erase_ssubset hi) (foldFace i D) (closed I D bad i hi))
  have mul : ((I.card:ℚ)+1)*weight I D ≤ ((I.card:ℚ)+1)*weight I (fun _=>1) := by linarith
  exact le_of_mul_le_mul_left mul (by positivity)

end OMA.CubicWeights
