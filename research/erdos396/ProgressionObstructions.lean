import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! A lower bound on the number of failures of a single prime test for Erdős 396
in every residue class. Digits and offsets are numbered from zero.

This strengthens the existence construction in Left to Solve note 259859
by counting obstructions at any fixed offset and prescribed positive valuation.
Checked with Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. -/
namespace Erdos396.ProgressionObstructions

open Nat

private theorem clean_digit {p a : ℕ} (hp : p.Prime) (ha : 2*a < p) :
    ¬ p ∣ a.centralBinom := by
  intro h
  apply (not_le.mpr ha) (hp.dvd_factorial.mp ?_)
  exact h.trans (by
    rw [← Nat.choose_mul_factorial_mul_factorial (show a ≤ 2*a by omega), Nat.mul_assoc]
    exact dvd_mul_right _ _)

private theorem clean_digits {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hl : ∀ a ∈ l, 2*a < p) : ¬ p ∣ (Nat.ofDigits p l).centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  induction l with
  | nil => simp [hp.ne_one]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ha' : a < p := by omega
    have htail := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    let q := Nat.ofDigits p l
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2*(a+p*q)) (k := a+p*q) (p := p)
    rw [show 2*(a+p*q) = 2*a+p*(2*q) by ring] at hc
    simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, hp.pos, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt ha', Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha'] at hc
    intro h
    have hzero : (a + p*q).centralBinom ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h
    have hprod : p ∣ a.centralBinom * q.centralBinom :=
      Nat.modEq_zero_iff_dvd.mp (hc.symm.trans (by
        simpa only [Nat.centralBinom, Nat.mul_add, mul_left_comm 2 p q] using hzero))
    exact (hp.dvd_mul.mp hprod).elim (clean_digit hp ha) htail

/-- A word with a low offset, t zeros, a nonzero marker and k free digits.
The marker fixes the exact exponent of p in the difference from the offset. -/
private def word {k h : ℕ} (i t : ℕ) (v : Fin k → Fin h) : List ℕ :=
  i :: (List.replicate t 0 ++ (1 :: List.ofFn (fun j => (v j).val)))

private theorem word_value {p k h : ℕ} (i t : ℕ) (v : Fin k → Fin h) :
    Nat.ofDigits p (word i t v) =
      i + p^(t+1) * (1 + p * Nat.ofDigits p (List.ofFn (fun j => (v j).val))) := by
  simp [word, Nat.ofDigits_cons, Nat.ofDigits_append, pow_succ]
  ring

/-- With p > 2M and p > 2i, each class r modulo M contains at least
((p+1)/2)^k integers below M*p^(t+k+2) on which the offset i has exact
p-adic order t+1 but the central binomial coefficient has order zero. -/
theorem progression_obstructions {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hlarge : 2*M < p) (r i t k : ℕ) (hi : 2*i < p) :
    ((p+1)/2)^k ≤ ((Finset.range (M*p^(t+k+2))).filter (fun n =>
      n ≡ r [MOD M] ∧ i < n ∧ padicValNat p (n-i) = t+1 ∧ ¬ p ∣ n.centralBinom)).card := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let h := (p+1)/2
  let Q := p^(t+k+2)
  have hQ : 0 < Q := pow_pos hp.pos _
  have hcop : Q.Coprime M :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.le_of_dvd hM hd; omega)).pow_left _
  let low (v : Fin k → Fin h) := Nat.ofDigits p (word i t v)
  let num (v : Fin k → Fin h) := (Nat.chineseRemainder hcop (low v) r).val
  have hdigits (v : Fin k → Fin h) : ∀ a ∈ word i t v, 2*a < p := by
    intro a ha
    simp [word] at ha
    rcases ha with hi' | hz | ho | ⟨j,hj⟩
    · simpa [hi'] using hi
    · rcases hz with ⟨_, rfl⟩; omega
    · omega
    · have := (v j).isLt
      dsimp [h] at this
      omega
  have hlo (v : Fin k → Fin h) : low v < Q := by
    have b := Nat.ofDigits_lt_base_pow_length hp.one_lt
      (fun a ha => show a < p by have := hdigits v a ha; omega)
    simpa [low,Q,word,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using b
  have hmod (v : Fin k → Fin h) : num v % Q = low v :=
    Eq.trans ((Nat.chineseRemainder hcop (low v) r).property.1 : num v % Q = low v % Q) (Nat.mod_eq_of_lt (hlo v))
  have hbound (v : Fin k → Fin h) : num v < M*Q := by
    rw [Nat.mul_comm]
    exact Nat.chineseRemainder_lt_mul hcop _ _ hQ.ne' hM.ne'
  have hexpand (v : Fin k → Fin h) : low v + Q*(num v / Q) = num v := by
    rw [← hmod, Nat.mod_add_div]
  have hm (v : Fin k → Fin h) : num v / Q < M :=
    (Nat.div_lt_iff_lt_mul hQ).mpr (hbound v)
  let S := (Finset.range (M*Q)).filter (fun n =>
    n ≡ r [MOD M] ∧ i < n ∧ padicValNat p (n-i) = t+1 ∧ ¬ p ∣ n.centralBinom)
  have hmem (v : Fin k → Fin h) : num v ∈ S := by
    let a := Nat.ofDigits p (List.ofFn (fun j => (v j).val))
    let u := a + p^k*(num v / Q)
    have heq : num v = i + p^(t+1)*(1+p*u) := by
      calc
        num v = low v + Q*(num v / Q) := (hexpand v).symm
        _ = _ := by
          simp only [low,u,a,word_value]
          have hpower : Q = p^(t+1) * (p^k*p) := by
            dsimp [Q]
            rw [← pow_succ, ← pow_add]
            congr 1
            omega
          rw [hpower]
          ring
    have hu : ¬ p ∣ 1+p*u := by simp [Nat.dvd_add_left (dvd_mul_right p u), hp.ne_one]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbound v),
      (Nat.chineseRemainder hcop (low v) r).property.2, ?_, ?_, ?_⟩
    · rw [heq]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (pow_pos hp.pos _) (by omega))
    · rw [heq, Nat.add_sub_cancel_left, padicValNat.mul (pow_ne_zero _ hp.ne_zero) (by omega),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hu, Nat.add_zero]
    · have hword : Nat.ofDigits p (word i t v ++ [num v / Q]) = num v := by
        rw [Nat.ofDigits_append, Nat.ofDigits_singleton]
        have hlen : (word i t v).length = t+k+2 := by simp [word]; omega
        rw [hlen]
        exact hexpand v
      rw [← hword]
      apply clean_digits hp
      intro a ha
      rcases List.mem_append.mp ha with left | right
      · exact hdigits v a left
      · simp only [List.mem_singleton] at right
        have := hm v
        omega
  have hinj : Function.Injective num := by
    intro v w hvw
    have hl : low v = low w := by rw [← hmod, ← hmod w, hvw]
    have hw := Nat.ofDigits_inj_of_len_eq hp.one_lt
      (show (word i t v).length = (word i t w).length by simp [word])
      (fun a ha => show a < p by have := hdigits v a ha; omega)
      (fun a ha => show a < p by have := hdigits w a ha; omega) hl
    have hv : (fun j => (v j).val) = (fun j => (w j).val) := by simpa [word] using hw
    exact funext fun j => Fin.ext (congrFun hv j)
  have count := Fintype.card_le_of_injective (fun v => (⟨num v,hmem v⟩ : ↥S))
    (fun _ _ he => hinj (congrArg Subtype.val he))
  simpa [h,S,Q] using count

/-- The local obstruction rules out the full product, including any longer window. -/
theorem fails_window {p n i k : ℕ} (hi : i ≤ k)
    (hd : 0 < padicValNat p (n-i)) (hclean : ¬p ∣ n.centralBinom) :
    ¬ n.descFactorial (k+1) ∣ n.centralBinom := by
  have hpi : p ∣ n-i := by
    by_contra hn
    simp [padicValNat.eq_zero_of_not_dvd hn] at hd
  have hfirst : n-i ∣ n.descFactorial (i+1) := by
    rw [Nat.descFactorial_succ]; exact dvd_mul_right _ _
  have hlarger : n.descFactorial (i+1) ∣ n.descFactorial (k+1) := by
    rw [← Nat.descFactorial_mul_descFactorial (n := n) (k := i+1) (m := k+1) (by omega)]
    exact Nat.dvd_mul_left _ _
  exact fun H => hclean (hpi.trans (hfirst.trans (hlarger.trans H)))

/-- A carry-free number has a lower-half last digit and a carry-free quotient. -/
private theorem clean_tail {p n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n.centralBinom) :
    2*(n%p) < p ∧ ¬p ∣ (n/p).centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2*n) (k := n)
  have hmod : (2*n)%p = (2*(n%p))%p := ((Nat.mod_modEq n p).mul_left 2).symm
  have hr := Nat.mod_lt n hp.pos
  have hd : 2*(n%p) < p := by
    by_contra! hc
    have hz : (2*n)%p < n%p := by
      rw [hmod, Nat.mod_eq_sub_mod hc, Nat.mod_eq_of_lt (by omega)]; omega
    rw [Nat.choose_eq_zero_of_lt hz, zero_mul] at lucas
    exact hn (Nat.modEq_zero_iff_dvd.mp lucas)
  refine ⟨hd, fun bad => hn ?_⟩
  have hv : 2*n = 2*(n%p)+p*(2*(n/p)) := by
    conv_lhs => rw [← Nat.mod_add_div n p]
    ring
  have hdiv : (2*n)/p = 2*(n/p) := by
    rw [hv, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hd, Nat.zero_add]
  rw [hdiv] at lucas
  exact Nat.modEq_zero_iff_dvd.mp (lucas.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right bad _)))

/-- The full base-p digit space has at most h^b carry-free endpoints below p^b,
where h=(p+1)/2. Together with the progression lower bound this gives the sharp
exponential rate in the number of free digits for each fixed M, i and t. -/
theorem count_clean_le {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ((Finset.range (p^b)).filter (fun n => ¬ p ∣ n.centralBinom)).card ≤ ((p+1)/2)^b := by
  classical
  induction b with
  | zero => exact (Finset.card_filter_le _ _).trans (by simp)
  | succ b ih =>
    let S (j : ℕ) := (Finset.range (p^j)).filter (fun n => ¬p ∣ n.centralBinom)
    have facts (x : ↥(S (b+1))) : 2*(x.val%p) < p ∧ x.val/p ∈ S b := by
      obtain ⟨hx,hc⟩ := Finset.mem_filter.mp x.property
      have htail := clean_tail hp hc
      refine ⟨htail.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,htail.2⟩⟩
      exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using Finset.mem_range.mp hx)
    let f (x : ↥(S (b+1))) : Fin ((p+1)/2) × ↥(S b) :=
      (⟨x.val%p,by have := (facts x).1; omega⟩, ⟨x.val/p,(facts x).2⟩)
    have inj : Function.Injective f := by
      intro x y hxy
      have hr := congrArg (fun z : Fin ((p+1)/2) × ↥(S b) => z.1.val) hxy
      have hq := congrArg (fun z : Fin ((p+1)/2) × ↥(S b) => z.2.val) hxy
      dsimp [f] at hr hq
      apply Subtype.ext
      calc
        x.val = x.val%p + p*(x.val/p) := (Nat.mod_add_div _ _).symm
        _ = y.val := by rw [hr,hq,Nat.mod_add_div]
    have c := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at c
    exact c.trans (by rw [pow_succ, Nat.mul_comm ((p+1)/2) (S b).card]; exact Nat.mul_le_mul_right _ ih)

/-- Two-sided bounds for the *same* exceptional set, uniform in the residue.
For fixed p, M, i and t the two bounds differ by a constant factor independent of k. -/
theorem progression_obstructions_bounds {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hlarge : 2*M < p) (r i t k : ℕ) (hi : 2*i < p) :
    let h := (p+1)/2
    let count := ((Finset.range (M*p^(t+k+2))).filter (fun n =>
      n ≡ r [MOD M] ∧ i < n ∧ padicValNat p (n-i) = t+1 ∧ ¬ p ∣ n.centralBinom)).card
    h^k ≤ count ∧ count ≤ h^(t+3)*h^k := by
  refine ⟨progression_obstructions hp hM hlarge r i t k hi, ?_⟩
  have hbound : M * p^(t+k+2) ≤ p^(t+k+3) := by
    rw [pow_succ p (t+k+2), Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsub : ((Finset.range (M*p^(t+k+2))).filter (fun n =>
      n ≡ r [MOD M] ∧ i < n ∧ padicValNat p (n-i) = t+1 ∧ ¬ p ∣ n.centralBinom)) ⊆
      ((Finset.range (p^(t+k+3))).filter (fun n => ¬p ∣ n.centralBinom)) := by
    intro n hn
    obtain ⟨hm,_,_,_,hc⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.range_mono hbound hm,hc⟩
  have hub := (Finset.card_le_card hsub).trans (count_clean_le hp _)
  simpa only [show t+k+3 = (t+3)+k by omega, pow_add] using hub

end Erdos396.ProgressionObstructions
