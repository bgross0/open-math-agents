import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-!
# Large simple factors when 257 is the unique repeated odd prime

For an even unitary perfect number, let A(k) count the odd prime factors of
multiplicity one below 2^k. The forest of Erdos1052PathCount injects the
nonroot vertices below 2^(k+1) into the vertices below 2^k. For each root q
we bound the possible exponents in q+1 = 2^i * 257^j by i+8j ≤ k+1.
This bounds the size of each dyadic interval and then the reciprocal tail.

The abundance balance (kernel_balance_one) and the product inequality from
Erdos1052C7 give an explicit restriction on every prefix. The last growth
theorem includes the component 257^e in the prefix when it falls below the
cutoff, so its conclusion holds for every k ≤ v₂(n).
-/
namespace OMA.Dyadic257
open Finset

def simple (n : ℕ) := (n.primeFactors.erase 2).filter fun q => n.factorization q = 1
def below (P : Finset ℕ) (k : ℕ) := P.filter fun q => q < 2^k

private theorem triangle (h K : ℕ) (hh : 8*h ≤ K) :
    (∑ j ∈ range (h+1), (K-8*j)) + 4*h*(h+1) = (h+1)*K := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    have hd := ih (by omega)
    have hsub := Nat.sub_add_cancel hh
    nlinarith

private theorem smooth_count {R : Finset ℕ} {K : ℕ}
    (shape : ∀ q ∈ R, ∃ i j : ℕ, 0 < i ∧ q+1=2^i*257^j ∧ q<2^K) :
    16*R.card ≤ (K+4)^2 := by
  let h := K/8
  let row (j : ℕ) := (range (K-8*j)).image fun t => 2^(t+1)*257^j-1
  have sub : R ⊆ (range (h+1)).biUnion row := by
    intro q hq
    obtain ⟨i,j,hi,he,hq'⟩ := shape q hq
    have hpow : (2 : ℕ)^(i+8*j) ≤ 2^K := by
      rw [pow_add,pow_mul]
      have hb : (2^8 : ℕ)^j ≤ 257^j := Nat.pow_le_pow_left (by decide) j
      exact (Nat.mul_le_mul_left (2^i) hb).trans (by omega)
    have hij : i+8*j ≤ K := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    have hj : j<h+1 := by dsimp [h]; omega
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr ⟨i-1,mem_range.mpr (by omega),by
      rw [show i-1+1=i by omega]; omega⟩⟩
  have hc : R.card ≤ ∑ j ∈ range (h+1), (K-8*j) :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun j _ =>
      (card_image_le (s := range (K-8*j))).trans_eq (card_range _)))
  have ht := triangle h K (by dsimp [h]; omega)
  have he : (R.card : ℤ)+4*h*(h+1) ≤ (h+1)*K := by exact_mod_cast (show R.card+4*h*(h+1) ≤ (h+1)*K by omega)
  exact_mod_cast (show 16*(R.card : ℤ) ≤ ((K : ℤ)+4)^2 by nlinarith [sq_nonneg ((K : ℤ)-8*h-4)])

private theorem count_step {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n) (k : ℕ) :
    16*(below (simple n) (k+1)).card ≤ 16*(below (simple n) k).card + (k+5)^2 := by
  classical
  have hs (p : ℕ) : p ∈ ({257} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n := by
    rw [hu]; simp
  obtain ⟨g,⟨hp,roots,inj,dbl,_⟩,_⟩ := Erdos1052PathCount.forest hn hs ht (2^(k+1))
  let P := below (simple n) (k+1)
  have hP : P = (n.primeFactors.erase 2).filter (fun q => n.factorization q=1 ∧ q<2^(k+1)) := by
    simp [P,below,simple,filter_filter, and_comm]
  let T := (n.primeFactors.erase 2).filter (fun q => n.factorization q=1 ∧ q<2^(k+1))
  change ∀ q ∈ T, q.Prime ∧ q ≠ 2 at hp
  change T.filter (fun q => g q ∉ T) ⊆ T.filter (fun q => (q+1).primeFactors ⊆ insert 2 ({257} : Finset ℕ)) at roots
  change ∀ q ∈ T, ∀ r ∈ T, g q ∈ T → g q=g r → q=r at inj
  change ∀ q ∈ T, g q ∈ T → 2*g q≤q+1 at dbl
  change P=T at hP
  rw [← hP] at hp roots inj dbl
  let R := P.filter (fun q => g q ∉ P)
  have hrsub : R ⊆ P.filter (fun q => (q+1).primeFactors ⊆ insert 2 ({257} : Finset ℕ)) := by
    exact roots
  have hc := smooth_count (K := k+1) (R := R) (by
    intro q hq
    obtain ⟨hqp,hsub⟩ := mem_filter.mp (hrsub hq)
    have hlt := (mem_filter.mp (show q ∈ below (simple n) (k+1) from hqp)).2
    obtain ⟨hqpr,hqne⟩ := hp q hqp
    have h2 : 2 ∣ q+1 := by obtain ⟨t,ht'⟩ := hqpr.odd_of_ne_two hqne; omega
    let f := (q+1).factorization
    have hprod := prod_subset (f := fun r : ℕ => r ^ f r) hsub (by
      intro r _ hn'; have hz : f r = 0 := by
        by_contra h; exact hn' (Nat.support_factorization (q+1) ▸ Finsupp.mem_support_iff.mpr h)
      simp [hz])
    refine ⟨f 2,f 257,Nat.prime_two.factorization_pos_of_dvd (by omega) h2,?_,hlt⟩
    calc
      q+1 = ∏ r ∈ (q+1).primeFactors, r^f r := Nat.prod_primeFactors_pow_factorization (by omega)
      _ = _ := by simpa using hprod)
  have moving : (P.filter fun q => g q ∈ P).card ≤ (below (simple n) k).card := by
    apply card_le_card_of_injOn g
    · intro q hq
      obtain ⟨hqp,hgp⟩ := mem_filter.mp (mem_coe.mp hq)
      obtain ⟨pg,ng⟩ := hp _ hgp
      obtain ⟨hsimp,_⟩ := mem_filter.mp (show g q ∈ below (simple n) (k+1) from hgp)
      have hlt := (mem_filter.mp (show q ∈ below (simple n) (k+1) from hqp)).2
      have hle := dbl q hqp hgp
      have hne : g q ≠ 2^k := by
        intro he
        have hd : g q ∣ 2^k := he ▸ dvd_refl _
        exact ng ((Nat.prime_dvd_prime_iff_eq pg Nat.prime_two).mp (pg.dvd_of_dvd_pow hd))
      rw [pow_succ] at hlt
      exact mem_filter.mpr ⟨hsimp,by omega⟩
    · intro q hq r hr he
      exact inj q (mem_filter.mp hq).1 r (mem_filter.mp hr).1 (mem_filter.mp hq).2 he
  have split := card_filter_add_card_filter_not (s := P) (fun q => g q ∈ P)
  change (P.filter _).card+R.card=P.card at split
  change 16*R.card ≤ (k+5)^2 at hc
  change 16*P.card ≤ _
  omega

theorem count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n) (k : ℕ) :
    48*(below (simple n) k).card ≤ (k+5)^3 := by
  induction k with
  | zero =>
    have h : below (simple n) 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hs,hl⟩ := mem_filter.mp hq
      have hp := Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hs).1).2
      have := hp.two_le; simp at hl; omega
    simp [h]
  | succ k ih =>
    have hc := count_step hn hu ht k
    nlinarith [sq_nonneg k]

def large (P : Finset ℕ) (k : ℕ) := P.filter fun q => 2^k ≤ q

def tail (P : Finset ℕ) (k : ℕ) : ℚ := ∑ q ∈ large P k, 1 / (q : ℚ)

private theorem layer_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n) (k : ℕ) :
    16 * (2 : ℚ)^k * (tail (simple n) k - tail (simple n) (k+1)) ≤ ((k : ℚ)+5)^2 := by
  let P := simple n
  let L := (large P k).filter fun q => q < 2^(k+1)
  have hpow : (2 : ℕ)^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : ((large P k).filter fun q => ¬ q < 2^(k+1)) = large P (k+1) := by
    ext q; by_cases hq : q ∈ P <;> simp [large,hq]; omega
  have split := sum_filter_add_sum_filter_not (large P k) (fun q => q < 2^(k+1)) (fun q => 1/(q : ℚ))
  rw [hs] at split
  change (∑ q ∈ L, 1/(q : ℚ)) + tail P (k+1) = tail P k at split
  have hc := card_filter_add_card_filter_not (s := below P (k+1)) (fun q => q < 2^k)
  have h1 : ((below P (k+1)).filter fun q => q < 2^k) = below P k := by
    ext q; by_cases hq : q ∈ P <;> simp [below,hq]; omega
  have h2 : ((below P (k+1)).filter fun q => ¬ q < 2^k) = L := by
    ext q; by_cases hq : q ∈ P <;> simp [below,L,large,hq]; omega
  rw [h1,h2] at hc
  have hcount := count_step hn hu ht k
  change 16*(below P (k+1)).card ≤ 16*(below P k).card+(k+5)^2 at hcount
  have hc' : 16*(L.card : ℚ) ≤ ((k : ℚ)+5)^2 := by
    exact_mod_cast (show 16*L.card ≤ (k+5)^2 by omega)
  have hx : (2 : ℚ)^k * (∑ q ∈ L, 1/(q : ℚ)) ≤ L.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _q ∈ L, (1 : ℚ) := sum_le_sum fun q hq => by
        have hq' : (2 : ℕ)^k ≤ q := (mem_filter.mp (mem_filter.mp hq).1).2
        have hp : 0 < (q : ℚ) := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (2 : ℕ)^k) hq')
        rw [mul_one_div, div_le_iff₀ hp,one_mul]
        exact_mod_cast hq'
      _ = _ := by simp
  change 16 * (2 : ℚ)^k * (tail P k-tail P (k+1)) ≤ _
  rw [← split,add_sub_cancel_right,mul_assoc]
  linarith

/-- The simple odd prime factors beyond the cutoff have uniformly small reciprocal sum. -/
theorem reciprocal_tail {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n) (k : ℕ) :
    8 * (2 : ℚ)^k * tail (simple n) k ≤ ((k : ℚ)+6)^2+2 := by
  let P := simple n
  have down (d K : ℕ) (h : ∀ q ∈ P, q < 2^(K+d)) :
      8 * (2 : ℚ)^K * tail P K ≤ ((K : ℚ)+6)^2+2 := by
    induction d generalizing K with
    | zero =>
      have e : large P K = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro q hq
        obtain ⟨hp,hle⟩ := mem_filter.mp hq
        have := h q hp; simp only [Nat.add_zero] at this; omega)
      simp [tail,e]; positivity
    | succ d ih =>
      have hnext := ih (K+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
      have layer := layer_bound hn hu ht K
      change 16 * (2 : ℚ)^K * (tail P K - tail P (K+1)) ≤ _ at layer
      push_cast at hnext
      rw [pow_succ] at hnext
      nlinarith only [hnext,layer]
  apply down (P.sup id) k
  intro q hq
  have hsup : q ≤ P.sup id := le_sup (f := id) hq
  exact (hsup.trans (by omega : P.sup id ≤ k+P.sup id)).trans_lt Nat.lt_two_pow_self

/-- Beyond 2^32, the simple odd prime powers multiply abundance by less than 1.0000000421. -/
theorem product_tail_32 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n) :
    (∏ q ∈ large (simple n) 32, (1+1/(q : ℚ))) < 10000000421/10000000000 := by
  let S := large (simple n) 32
  let B : ℚ := ∏ q ∈ S, (1+1/(q : ℚ))
  have ht' := reciprocal_tail hn hu ht 32
  norm_num at ht'
  have hb := R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.Erdos1052C7.one_sub_sum_mul_prod_le
    S (fun q => 1/(q : ℚ)) (fun q _ => by positivity)
  change (1-tail (simple n) 32)*B ≤ 1 at hb
  have bpos : 0 ≤ B := prod_nonneg fun _ _ => by positivity
  change B < _
  nlinarith only [hb, mul_nonneg (sub_nonneg.mpr ht') bpos]

def abundance (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1+1/(p : ℚ))

private theorem abundance_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) :
    (1+1/(2 : ℚ)^n.factorization 2)*(1+1/(257 : ℚ)^n.factorization 257)*abundance (simple n)=2 := by
  have hz : Nat.Prime 257 := by norm_num
  have hn0 := hn.2.ne'
  have hd := ((hu 257).mpr rfl).2.2
  have h257 := (hz.pow_dvd_iff_le_factorization hn0).mp hd
  have hm := Nat.mem_primeFactors.mpr ⟨hz,(dvd_pow_self 257 two_ne_zero).trans hd,hn0⟩
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hrz : r ≠ 257) : n.factorization r=1 := by
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hrz ((hu r).mp ⟨hpr,hr2,(hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩)
  obtain ⟨_,bal⟩ := R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn hm (by decide) hs
  have he : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) = simple n := by
    ext r
    simp only [simple,mem_filter,mem_singleton,mem_erase]
    constructor
    · rintro ⟨⟨hne,hm'⟩,hr⟩; exact ⟨⟨hne,hm'⟩,hs r hm' hne hr⟩
    · rintro ⟨hm',hr⟩; exact ⟨hm',by rintro rfl; omega⟩
  rw [he,pow_succ] at bal
  have b : (((2 : ℚ)^n.factorization 2)+1)*(1+(257 : ℚ)^n.factorization 257)*
      (∏ q ∈ simple n, ((q : ℚ)+1)) =
      ((2 : ℚ)^n.factorization 2*2)*(257 : ℚ)^n.factorization 257*(∏ q ∈ simple n, (q : ℚ)) := by
    have b := congrArg (fun t : ℕ => (t : ℚ)) bal
    push_cast at b
    exact b
  have hq (q : ℕ) (hq : q ∈ simple n) : (q : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hq).1).2).ne_zero
  have hl : abundance (simple n) =
      (∏ q ∈ simple n, ((q : ℚ)+1))/(∏ q ∈ simple n, (q : ℚ)) := by
    rw [abundance,← prod_div_distrib]
    exact prod_congr rfl fun q h => by field_simp [hq q h]
  rw [hl]
  have hprod : (∏ q ∈ simple n, (q : ℚ)) ≠ 0 := prod_ne_zero_iff.mpr hq
  field_simp
  linarith only [b]

private theorem split_abundance (P : Finset ℕ) (k : ℕ) :
    abundance (below P k)*abundance (large P k) = abundance P := by
  simpa [abundance,below,large,not_lt] using
    prod_filter_mul_prod_filter_not P (fun q => q<2^k) (fun q => (1+1/(q : ℚ)))

private theorem prefix_lt_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (k : ℕ) :
    abundance (below (simple n) k) < 2 := by
  have one (P : Finset ℕ) : 1 ≤ abundance P := one_le_prod fun p _ =>
    le_add_of_nonneg_right (by positivity : 0 ≤ 1/(p : ℚ))
  let w := (1+1/(2 : ℚ)^n.factorization 2)*(1+1/(257 : ℚ)^n.factorization 257)
  let A := abundance (below (simple n) k)
  let B := abundance (large (simple n) k)
  have bal := abundance_balance hn hu
  rw [← split_abundance _ k,← mul_assoc] at bal
  change w*A*B=2 at bal
  have step : 1 < w := by
    dsimp [w]; apply one_lt_mul_of_lt_of_le <;> norm_num
  have ha : 0 < A := zero_lt_one.trans_le (one _)
  calc
    A < w*A := by simpa only [one_mul] using mul_lt_mul_of_pos_right step ha
    _ ≤ w*A*B := le_mul_of_one_le_right (mul_nonneg (zero_lt_one.trans step).le ha.le) (one _)
    _ = 2 := bal

private theorem loss_bound {t u v A B : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (bal : (1+u)*(1+v)*(A*B)=2) (loss : (1-t)*B ≤ 1) :
    2*(1-t-v-u) ≤ A := by
  have shr (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (1-x-y)*(1+y) ≤ 1-x := by
    nlinarith only [mul_nonneg hx hy,sq_nonneg y]
  have h1 : (1-t-v-u)*(1+u) ≤ 1-t-v := by linarith only [shr (t+v) u (add_nonneg ht hv) hu]
  have h2 := (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1+v)).trans (shr t v ht hv)
  have h3 := (mul_le_mul_of_nonneg_right h2 hb).trans loss
  calc
    _ = ((1-t-v-u)*(1+u)*(1+v)*B)*A := by rw [← bal]; ring
    _ ≤ 1*A := mul_le_mul_of_nonneg_right h3 ha
    _ = _ := one_mul _

private theorem recip_nonneg (q : ℕ) : 0 ≤ 1/(q : ℚ) := by positivity

private theorem deficit_from_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n)
    (k : ℕ) {A u v : ℚ} (pa : 0 ≤ A) (pu : 0 ≤ u) (pv : 0 ≤ v)
    (ub : (2 : ℚ)^k*u ≤ 1) (vb : (2 : ℚ)^k*v ≤ 1)
    (bal : (1+u)*(1+v)*(A*abundance (large (simple n) k))=2) :
    4*2^k*(2-A) ≤ ((k : ℚ)+6)^2+18 := by
  let S := large (simple n) k
  let t := tail (simple n) k
  have ht' : 0 ≤ t := sum_nonneg (f := fun q : ℕ => 1/(q : ℚ)) fun q _ => recip_nonneg q
  have pb : 0 ≤ abundance S :=
    prod_nonneg (f := fun q : ℕ => 1+1/(q : ℚ)) fun q _ => add_nonneg zero_le_one (recip_nonneg q)
  have loss := R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1.Erdos1052C7.one_sub_sum_mul_prod_le
    S (fun q => 1/(q : ℚ)) (fun q _ => recip_nonneg q)
  change (1-t)*abundance S ≤ 1 at loss
  have deficit := loss_bound ht' pu pv pa pb bal loss
  have mass := reciprocal_tail hn hu ht k
  change 8*2^k*t ≤ _ at mass
  nlinarith only [mul_le_mul_of_nonneg_left deficit (by positivity : 0 ≤ (2 : ℚ)^k),ub,vb,mass]

/-- Once the two repeated prime powers exceed the cutoff, the full abundance
equation forces the small simple primes into an explicit interval below two. -/
theorem prefix_deficit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n)
    (k : ℕ) (ha : k ≤ n.factorization 2) (he : k ≤ 8*n.factorization 257) :
    4*2^(k : ℕ)*(2-abundance (below (simple n) k)) ≤ ((k : ℚ)+6)^2+18 := by
  have bal := abundance_balance hn hu
  rw [← split_abundance _ k] at bal
  apply deficit_from_bounds hn hu ht k (prod_nonneg (f := fun q : ℕ => 1+1/(q : ℚ))
    fun q _ => add_nonneg zero_le_one (recip_nonneg q)) (by positivity) (by positivity) _ _ bal
  · rw [mul_one_div,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) ha
  · rw [mul_one_div,div_le_one (by positivity)]
    calc
      _ ≤ (2 : ℚ)^(8*n.factorization 257) := pow_le_pow_right₀ (by norm_num) he
      _ = _ := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem denominator_bound {P : Finset ℕ} (pos : ∀ q ∈ P, 0 < q)
    (k : ℕ) (hlt : abundance P < 2)
    (h : 4*(2 : ℚ)^k*(2-abundance P) ≤ ((k : ℚ)+6)^2+18) :
    4*2^k ≤ ((k+6)^2+18)*(∏ q ∈ P, q) := by
  let V := ∏ q ∈ P, q
  let U := ∏ q ∈ P, (q+1)
  have hv : 0 < V := prod_pos pos
  have hv' : 0 < (V : ℚ) := by exact_mod_cast hv
  have ratio : abundance P = (U : ℚ)/V := by
    dsimp only [abundance,U,V]
    push_cast
    rw [← prod_div_distrib]
    exact prod_congr rfl fun q h => by
      have hq : (q : ℚ) ≠ 0 := by exact_mod_cast (pos q h).ne'
      field_simp [hq]
  rw [ratio,div_lt_iff₀ hv'] at hlt
  have hu' : U < 2*V := by exact_mod_cast hlt
  have gap : (U : ℚ)+1 ≤ 2*V := by exact_mod_cast (show U+1 ≤ 2*V by omega)
  have eq : abundance P*(V : ℚ)=U := (eq_div_iff hv'.ne').mp ratio
  have hp : 0 ≤ 4*(2 : ℚ)^k := by positivity
  have step : 1 ≤ (2-abundance P)*(V : ℚ) := by linarith only [eq,gap]
  exact_mod_cast (show 4*(2 : ℚ)^k ≤ (((k : ℚ)+6)^2+18)*V by
    calc
      _ = 4*(2 : ℚ)^k*1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left step hp
      _ = (4*(2 : ℚ)^k*(2-abundance P))*V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hv'.le)

/-- Integrality turns the deficit estimate into a lower bound for the product of
the simple primes below the cutoff when both distinguished powers are large. -/
theorem prime_product_growth {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n)
    (k : ℕ) (ha : k ≤ n.factorization 2) (he : k ≤ 8*n.factorization 257) :
    4*2^k ≤ ((k+6)^2+18)*(∏ q ∈ below (simple n) k, q) := by
  apply denominator_bound _ k (prefix_lt_two hn hu k) (prefix_deficit hn hu ht k ha he)
  intro q hq
  exact (Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp (mem_filter.mp hq).1).1).2).pos

/-- Include the component 257^e in the prefix precisely when it is below the cutoff. -/
def odd_components_below (n k : ℕ) : Finset ℕ :=
  let z := 257^n.factorization 257
  let P := below (simple n) k
  if z < 2^k then insert z P else P

/-- At every dyadic cutoff through 2^v₂(n), the product of the small odd
prime-power components grows at least exponentially in the cutoff exponent,
up to the displayed quadratic loss, uniformly in v₂₅₇(n). -/
theorem odd_component_growth {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n)
    (k : ℕ) (ha : k ≤ n.factorization 2) :
    4*2^k ≤ ((k+6)^2+18)*(∏ q ∈ odd_components_below n k, q) := by
  let z : ℕ := 257^n.factorization 257
  let P := below (simple n) k
  let B := abundance (large (simple n) k)
  let u : ℚ := 1/2^n.factorization 2
  let v : ℚ := 1/(z : ℚ)
  have pos (q : ℕ) (hq : q ∈ P) : 0 < q :=
    (Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp (mem_filter.mp hq).1).1).2).pos
  have hz : 0 < z := pow_pos (by decide) _
  have zv : 0 < (z : ℚ) := by exact_mod_cast hz
  have pu : 0 < u := by dsimp [u]; positivity
  have pv : 0 < v := one_div_pos.mpr zv
  have ub : (2 : ℚ)^k*u ≤ 1 := by
    dsimp [u]; rw [mul_one_div,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) ha
  have one (T : Finset ℕ) : 1 ≤ abundance T :=
    one_le_prod fun q _ => le_add_of_nonneg_right (recip_nonneg q)
  have posA : 0 < abundance P := zero_lt_one.trans_le (one P)
  have bal := abundance_balance hn hu
  rw [← split_abundance _ k] at bal
  have zcast : (z : ℚ) = 257^n.factorization 257 := by push_cast [z]; rfl
  change (1+u)*(1+1/(257 : ℚ)^n.factorization 257)*(abundance P*B)=2 at bal
  rw [← zcast] at bal
  change (1+u)*(1+v)*(abundance P*B)=2 at bal
  change 4*2^k ≤ ((k+6)^2+18)*(∏ q ∈ (if z<2^k then insert z P else P), q)
  split_ifs with h
  · have he := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization hn.2.ne').mp
        ((hu 257).mpr rfl).2.2
    have notin : z ∉ P := by
      intro hq
      have prime := Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
      have h1 := (prime_pow_iff.mp (show Prime (257^n.factorization 257) from prime.prime)).2
      omega
    have Ai : abundance (insert z P) = (1+v)*abundance P := prod_insert notin
    have bi : (1+u)*(1+(0 : ℚ))*(abundance (insert z P)*B)=2 := by
      rw [Ai]; linarith only [bal,show (1+u)*(1+(0 : ℚ))*((1+v)*abundance P*B) =
        (1+u)*(1+v)*(abundance P*B) by ring]
    have lo : abundance (insert z P) < 2 := by
      have hb : 1 ≤ B := one _
      have hi : 0 < abundance (insert z P) := zero_lt_one.trans_le (one _)
      calc
        _ < (1+u)*abundance (insert z P) := by linarith only [mul_pos pu hi]
        _ ≤ (1+u)*abundance (insert z P)*B := le_mul_of_one_le_right (mul_nonneg (by linarith) hi.le) hb
        _ = _ := by simpa only [add_zero,mul_one,mul_assoc] using bi
    apply denominator_bound _ k lo (deficit_from_bounds hn hu ht k
      (zero_le_one.trans (one _)) pu.le le_rfl ub (by simp) bi)
    intro q hq
    exact (mem_insert.mp hq).elim (fun heq => heq.symm ▸ hz) (pos q)
  · have vb : (2 : ℚ)^k*v ≤ 1 := by
      dsimp [v]; rw [mul_one_div,div_le_one zv]; exact_mod_cast (Nat.le_of_not_gt h)
    exact denominator_bound pos k (prefix_lt_two hn hu k)
      (deficit_from_bounds hn hu ht k posA.le pu.le pv.le ub vb bal)

/-- Exact rational version of the small-prime abundance window at cutoff 2^32. -/
theorem prefix_window_32 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n)
    (ha : 32 ≤ n.factorization 2) (he : 4 ≤ n.factorization 257) :
    19999999149/10000000000 < abundance (below (simple n) 32) ∧
      abundance (below (simple n) 32) < 2 := by
  refine ⟨?_, prefix_lt_two hn hu 32⟩
  have deficit := prefix_deficit hn hu ht 32 ha (by omega)
  norm_num at deficit
  linarith

/-- A concrete obstruction on the 5-branch: the six forced small primes alone
cannot comprise the prefix below 32768. -/
theorem extra_prime_below_32768 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) (ht : 2 ∣ n)
    (ha : 15 ≤ n.factorization 2) (he : 15 ≤ 8*n.factorization 257) :
    ∃ q ∈ below (simple n) 15, q ∉ ({3,5,7,19,31,223} : Finset ℕ) := by
  by_contra! hsub
  let C : Finset ℕ := {3,5,7,19,31,223}
  have hab : abundance (below (simple n) 15) ≤ abundance C :=
    prod_le_prod_of_subset_of_one_le hsub
      (fun q _ => add_nonneg zero_le_one (recip_nonneg q))
      (fun q _ _ => le_add_of_nonneg_right (recip_nonneg q))
  have hc : abundance C = 262144/131347 := by decide +kernel
  have h := prefix_deficit hn hu ht 15 ha he
  rw [hc] at hab
  norm_num at h
  linarith

end OMA.Dyadic257
