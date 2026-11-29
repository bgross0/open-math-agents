import CubicDemand

/-! # Exact reciprocal-distance weight threshold for multiple target pebbles

For every finite m-cube with a pendant target and every t ≥ 1, the maximum
weight of a configuration unable to put t pebbles on the target equals
(t * 2^(m+1) - 1)/(m+1). The extremal configuration consists of a
single pile on the antipode of the attachment vertex.
-/
namespace OMA.CubicWeights
open Finset PebblingNumberConjecture

theorem ones_formula (I : Finset ℕ) :
    ((I.card:ℚ)+1)*weight I (fun _=>1)=2^(I.card+1)-1 := by
  revert I
  intro I₀
  refine Finset.strongInductionOn I₀ ?_
  intro I ih
  by_cases empty : I=∅
  · subst I; norm_num [weight]
  have pos : (0:ℚ)<I.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  have face (i : ℕ) (hi : i∈I) :
      (I.card:ℚ)*weight (I.erase i) (fun _=>1)=2^I.card-1 := by
    have h := ih (I.erase i) (erase_ssubset hi)
    have card : (I.erase i).card+1=I.card := by
      rw [card_erase_of_mem hi]; have := card_pos.mpr (show I.Nonempty from ⟨i,hi⟩); omega
    have cast : ((I.erase i).card:ℚ)+1=I.card := by exact_mod_cast card
    rwa [cast,card] at h
  have sum := sum_congr rfl face
  rw [←mul_sum,sum_const,nsmul_eq_mul] at sum
  have reduce := mul_left_cancel₀ pos.ne' sum
  have ident := facet_identity I (fun _=>1) (by decide)
  have f (i : ℕ) : foldFace i (fun _=>1)=fun _=>1 := by funext; simp [foldFace]
  have b : budget I (fun _=>1)=2^I.card := by simp [budget]
  simp only [f,b,reduce,Nat.cast_pow,Nat.cast_ofNat] at ident
  rw [pow_succ]; linarith

private theorem path_trans {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B C : V→ℕ}
    (ab : IsReachable G A B) (bc : IsReachable G B C) : IsReachable G A C := by
  obtain ⟨q⟩ := bc
  induction q with
  | refl => exact ab
  | step _ last ih => obtain ⟨p⟩ := ih; exact ⟨.step p last⟩

private theorem path_add {V : Type} [DecidableEq V] {G : SimpleGraph V} {A B : V→ℕ}
    (p : IsReachable G A B) (F : V→ℕ) :
    IsReachable G (fun v=>A v+F v) (fun v=>B v+F v) := by
  obtain ⟨q⟩ := p
  induction q with
  | refl => exact .refl _ _
  | step _ last ih =>
    obtain ⟨r⟩ := ih
    obtain ⟨v,w,ok,adj,rfl⟩ := last
    refine ⟨.step r ⟨v,w,ok.trans (Nat.le_add_right _ _),adj,?_⟩⟩
    funext x
    by_cases fw : x=w <;> by_cases fv : x=v <;> simp_all <;> omega

private theorem cash {I : Finset ℕ} (t : ℕ) (A : Vertex I→ℕ)
    (ok : 2*t ≤ A (label I ∅)) :
    ∃ B, IsReachable (pendant I) A B ∧ A none+t ≤ B none := by
  induction t generalizing A with
  | zero => exact ⟨A,.refl _ _,by omega⟩
  | succ t ih =>
    let v := label I ∅
    have notLeaf : v≠none := by simp [v,label]
    let C := fun x=>if x=none then A x+1 else if x=v then A x-2 else A x
    have move : IsPebblingMove (pendant I) A C := ⟨v,none,by dsimp [v]; omega,leaf_adj I,rfl⟩
    have remain : 2*t≤C (label I ∅) := by change 2*t≤C v; simp [C,notLeaf]; change _≤A (label I ∅)-2; omega
    obtain ⟨B,p,done⟩ := ih C remain
    refine ⟨B,path_trans ⟨.step (.refl _) move⟩ p,?_⟩
    simp [C] at done; omega

private theorem from_origin {I : Finset ℕ} (P : Vertex I→ℕ) {t : ℕ} {B : Pile}
    (p : Steps I (pile I fun s=>P (label I s)) B) (ok : 2*t≤B.count ∅) :
    ∃ Q, IsReachable (pendant I) P Q ∧ t≤Q none := by
  let P₀ : Vertex I→ℕ := fun v=>if v=none then 0 else P v
  let F : Vertex I→ℕ := fun v=>if v=none then P v else 0
  have labels (s) : P₀ (label I s)=P (label I s) := by simp [P₀,label]
  have source : placed I (pile I fun s=>P (label I s))=P₀ := by
    simpa only [labels] using placed_pile I P₀ (by simp [P₀])
  have first := actual_path p
  rw [source] at first
  have add := path_add first F
  have restore : (fun v=>P₀ v+F v)=P := by funext v; by_cases h:v=none <;> simp [P₀,F,h]
  rw [restore] at add
  have sub := Multiset.le_count_iff_replicate_le.mp ok
  have cnt := Multiset.map_le_map (f:=label I) sub
  rw [Multiset.map_replicate,←Multiset.le_count_iff_replicate_le] at cnt
  change 2*t≤placed I B (label I ∅) at cnt
  obtain ⟨Q,tail,done⟩ := cash t (fun v=>placed I B v+F v) (cnt.trans (Nat.le_add_right _ _))
  exact ⟨Q,path_trans add tail,by omega⟩

def limit (m t : ℕ) : ℚ := ((t:ℚ)*2^(m+1)-1)/(m+1)

/-- Every configuration whose weight exceeds the stated value delivers
t pebbles to the leaf, throughout the family. -/
theorem demand_upper (I : Finset ℕ) {t : ℕ} (ht : 1≤t) (P : Vertex I→ℕ)
    (unsolved : ¬∃ B, IsReachable (pendant I) P B ∧ t≤B none) :
    weight I (fun s=>P (label I s)) ≤ limit I.card t := by
  by_contra! excess
  let D := fun s=>P (label I s)
  let A := pile I D
  have positive : 0<(I.card:ℚ)+1 := by positivity
  have base := ones_formula I
  have q : ((2*t-2:ℕ):ℚ) = 2*(t:ℚ)-2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have thr : weight I (fun _=>1)+(2*t-2:ℕ)*cubeCost I.card=limit I.card t := by
    unfold cubeCost limit
    rw [q,eq_div_iff positive.ne',add_mul,mul_assoc,div_mul_cancel₀ _ positive.ne',mul_comm (weight _ _) _,base,pow_succ]
    ring
  have supp : supported I A := by
    intro s m
    by_contra ns
    have h : (pile I D).count s=0 := by
      unfold pile
      rw [Multiset.count_sum']
      apply sum_eq_zero
      intro j jm
      have ne : j≠s := fun e=>ns (e ▸ mem_powerset.mp jm)
      simp [Multiset.count_replicate,ne]
    exact (Multiset.count_pos.mpr m).ne' h
  obtain ⟨B,path,done⟩ := extra_pebbles I (2*t-2) A supp
    (by rw [thr,value_pile]; exact excess)
  exact unsolved (from_origin P path (by omega))

private def potentialWeight (I : Finset ℕ) (v : Vertex I) : ℕ :=
  2^(I.card+1-height v)
private def potential (I : Finset ℕ) (P : Vertex I→ℕ) :=
  ∑ v, P v*potentialWeight I v

private theorem edge_cost {I : Finset ℕ} {v w : Vertex I} (adj : (pendant I).Adj v w) :
    potentialWeight I w ≤ 2*potentialWeight I v := by
  have step : height v ≤ height w+1 :=
    adj.2.elim (fun h=>le_of_eq (toward_height h)) (fun h=>by have := toward_height h; omega)
  unfold potentialWeight
  rw [←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem nonincrease {I : Finset ℕ} {A B : Vertex I→ℕ}
    (p : IsReachable (pendant I) A B) : potential I B ≤ potential I A := by
  obtain ⟨path⟩ := p
  induction path with
  | refl => exact le_rfl
  | @step D E path last ih =>
    obtain ⟨v,w,ok,adj,hE⟩ := last
    have ne := adj.ne
    apply le_trans _ ih
    have bal (u : Vertex I) : E u*potentialWeight I u+(if u=v then 2*potentialWeight I v else 0) =
        D u*potentialWeight I u+(if u=w then potentialWeight I w else 0) := by
      rw [hE]
      by_cases uv : u=v
      · subst u
        simp [ne]
        rw [←Nat.add_mul, Nat.sub_add_cancel ok]
      · by_cases uw : u=w
        · subst u; simp [uv,Nat.add_mul]
        · simp [uv,uw]
    have sum := sum_congr (s₁:=univ) rfl (fun u _=>bal u)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at sum
    have cost := edge_cost adj
    unfold potential
    omega

/-- The antipodal stack one pebble below t times the cost of the longest
path is unsolvable even if moves away from the target are allowed. -/
theorem sharp_stack (I : Finset ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∃ P : Vertex I→ℕ, (¬∃ B, IsReachable (pendant I) P B ∧ t≤B none) ∧
      weight I (fun s=>P (label I s))=limit I.card t := by
  let M := 2^(I.card+1)
  let N := t*M-1
  let far := label I I
  let P : Vertex I→ℕ := fun v=>if v=far then N else 0
  have farWt : potentialWeight I far=1 := by simp [far,label,height,potentialWeight]
  have rootWt : potentialWeight I none=M := by simp [potentialWeight,height,M]
  have initial : potential I P=N := by
    unfold potential
    simp [P,ite_mul,farWt]
  refine ⟨P,?_,?_⟩
  · rintro ⟨B,path,done⟩
    have no := nonincrease path
    have lo : B none*potentialWeight I none ≤ potential I B :=
      single_le_sum (f:=fun v=>B v*potentialWeight I v) (fun _ _=>Nat.zero_le _) (mem_univ none)
    rw [initial] at no
    rw [rootWt] at lo
    have enough := Nat.mul_le_mul_right M done
    have pos : 0<t*M := Nat.mul_pos (by omega) (by dsimp [M]; positivity)
    dsimp [N] at no
    omega
  · unfold weight
    rw [sum_eq_single I]
    · have pos : 1≤t*M := Nat.mul_pos (by omega) (by dsimp [M]; positivity)
      simp only [P,far,if_pos rfl,N,Nat.cast_sub pos,Nat.cast_one,Nat.cast_mul,M,Nat.cast_pow,Nat.cast_ofNat,limit]
    · intro s sm ne
      have distinct : label I s≠far := by
        intro eq
        apply ne
        simpa [label,far,inter_eq_left.mpr (mem_powerset.mp sm)] using congrArg Subtype.val (Option.some.inj eq)
      simp [P,distinct]
    · simp

/-- For each finite cube and every positive leaf demand, the set of all
unreachable configuration weights has this maximum. -/
theorem exact_demand_threshold (I : Finset ℕ) {t : ℕ} (ht : 1≤t) :
    IsGreatest {w : ℚ | ∃ P : Vertex I→ℕ, (¬∃ B, IsReachable (pendant I) P B ∧ t≤B none) ∧
      w=∑ s∈I.powerset, (P (label I s):ℚ)/(pendant I).dist (label I s) none} (limit I.card t) := by
  have metric (P : Vertex I→ℕ) :
      (∑ s∈I.powerset, (P (label I s):ℚ)/(pendant I).dist (label I s) none)=weight I (fun s=>P (label I s)) := by
    apply sum_congr rfl
    intro s sm
    rw [distance_to_leaf (mem_powerset.mp sm)]
    simp
  obtain ⟨P,bad,atLimit⟩ := sharp_stack I ht
  refine ⟨⟨P,bad,(metric P |>.trans atLimit).symm⟩,?_⟩
  rintro w ⟨Q,no,rfl⟩
  rw [metric Q]
  exact demand_upper I ht Q no

end OMA.CubicWeights
