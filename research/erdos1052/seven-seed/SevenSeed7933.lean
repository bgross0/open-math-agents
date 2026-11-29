import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# A forced prime chain for the sole repeated odd component 3^7

For a unitary perfect number with only one repeated odd prime, a ternary
exponent of seven forces 31 into the simple support once the exponent-five
case is excluded. The unique prime divisor of the dyadic seed supplying 31
through the stripped support is at least 7933.

The proof of `transfer` uses the balance obtained by removing 23, 137 and
547 in the merged exponent-seven reduction. The reconstruction lemma is
from @mijuny's PR 80674. The small-divisor and parity-specific exponent
sieves are the merged reductions 9284 and 13048. The accompanying module
`SevenSeedResult` supplies the exponent-five exclusion from @nocluetoday's
PR 52334. The table here checks 64 potential source primes and their orders.
-/

namespace OMA.SevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2 (stripped_seven)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 (sieve_e7 lower_e7)

private theorem reconstruct_upn {a e z : ℕ} {R : Finset ℕ}
    (ha : 1 ≤ a) (he : 2 ≤ e) (hzp : z.Prime) (hz2 : z ≠ 2)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ z)
    (hbal : (1 + 2 ^ a) * (1 + z ^ e) * ∏ p ∈ R, (1 + p) = 2 * (2 ^ a * z ^ e * ∏ p ∈ R, p)) :
    let n := 2 ^ a * z ^ e * ∏ p ∈ R, p
    Erdos1052.IsUnitaryPerfect n ∧
    padicValNat 2 n = a ∧
    n.factorization z = e ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) ∧
    (∀ p : ℕ, p.Prime → (p ∣ n ↔ p = 2 ∨ p = z ∨ p ∈ R)) := by
  classical
  set n := 2 ^ a * z ^ e * ∏ p ∈ R, p
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hze0 : z ^ e ≠ 0 := pow_ne_zero e hzp.ne_zero
  have hR0 : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hR p hp).1.ne_zero
  have hn0 : n ≠ 0 := mul_ne_zero (mul_ne_zero h2a0 hze0) hR0
  have n_fac : ∀ q : ℕ, n.factorization q =
      if q = 2 then a else if q = z then e else if q ∈ R then 1 else 0 := by
    intro q
    dsimp [n]
    rw [Nat.factorization_mul (mul_ne_zero h2a0 hze0) hR0,
        Nat.factorization_mul h2a0 hze0,
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow hzp,
        Nat.factorization_prod (fun p hp => (hR p hp).1.ne_zero),
        Finsupp.finsetSum_apply]
    have hsum : ∑ p ∈ R, p.factorization q = if q ∈ R then 1 else 0 := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [(hR p hp).1.factorization, Finsupp.single_apply])]
      exact Finset.sum_ite_eq' R q (fun _ => 1)
    rw [hsum, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hq2 : q = 2
    · subst hq2
      have h2R : (2 : ℕ) ∉ R := fun h => (hR 2 h).2.1 rfl
      simp [hz2, h2R]
    · by_cases hqz : q = z
      · subst hqz
        have hqR : q ∉ R := fun h => (hR q h).2.2 rfl
        simp [hq2, Ne.symm hq2, hqR]
      · simp [hq2, hqz, Ne.symm hq2, Ne.symm hqz]
  have n_pf : n.primeFactors = insert 2 (insert z R) := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, n_fac]
    by_cases hq2 : q = 2
    · subst hq2; simp; omega
    · by_cases hqz : q = z
      · subst hqz; simp [hq2]; omega
      · by_cases hqR : q ∈ R <;> simp [hq2, hqz, hqR]
  have h2_notin : (2 : ℕ) ∉ insert z R := by
    simp only [Finset.mem_insert]
    rintro (h | h)
    · exact hz2 h.symm
    · exact (hR 2 h).2.1 rfl
  have hz_notin : z ∉ R := fun h => (hR z h).2.2 rfl
  have hprod_eq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ a) * (1 + z ^ e) * ∏ p ∈ R, (1 + p) := by
    rw [n_pf, Finset.prod_insert h2_notin, Finset.prod_insert hz_notin]
    have e2 : n.factorization 2 = a := by rw [n_fac]; simp
    have ez : n.factorization z = e := by rw [n_fac]; simp [hz2]
    have eR : ∏ p ∈ R, (1 + p ^ n.factorization p) = ∏ p ∈ R, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have ep : n.factorization p = 1 := by
        rw [n_fac]; simp [(hR p hp).2.1, (hR p hp).2.2, hp]
      rw [ep, pow_one]
    rw [e2, ez, eR, mul_assoc]
  have hupn : Erdos1052.IsUnitaryPerfect n := by
    have hs1 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add hn0
    have hs2 := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0
    rw [hs2, hprod_eq] at hs1
    refine ⟨?_, Nat.pos_of_ne_zero hn0⟩
    omega
  have hpad : padicValNat 2 n = a := by
    rw [← Nat.factorization_def n Nat.prime_two, n_fac]; simp
  have hfz : n.factorization z = e := by
    rw [n_fac]; simp [hz2]
  have honly : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z := by
    intro p
    constructor
    · rintro ⟨hpp, hp2, hp2n⟩
      have hle2 := (hpp.pow_dvd_iff_le_factorization hn0).mp hp2n
      rw [n_fac] at hle2
      by_cases hpz : p = z
      · exact hpz
      · by_cases hpR : p ∈ R <;> simp [hp2, hpz, hpR] at hle2
    · rintro rfl
      refine ⟨hzp, hz2, (hzp.pow_dvd_iff_le_factorization hn0).mpr ?_⟩
      rw [hfz]; exact he
  have hdvd_iff : ∀ p : ℕ, p.Prime → (p ∣ n ↔ p = 2 ∨ p = z ∨ p ∈ R) := by
    intro p hpp
    have : p ∣ n ↔ p ∈ n.primeFactors := by
      simp [Nat.mem_primeFactors, hpp, hn0]
    rw [this, n_pf, Finset.mem_insert, Finset.mem_insert]
  exact ⟨hupn, hpad, hfz, honly, hdvd_iff⟩

/-- A seven-case balance lacking 31 gives an actual unitary perfect number
with sole repeated odd component 3^5 and the very same dyadic exponent. -/
theorem transfer {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P) (h31 : 31 ∉ P)
    (E : (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^7*(∏ p ∈ P,p)) :
    ∃ n, Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n = a ∧ n.factorization 3 = 5 ∧
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) := by
  let T := P \ {23,137,547}
  have sub : T ⊆ P := sdiff_subset
  have stripped := stripped_seven hP E
  change (2^a+1)*256*(∏ p ∈ T,(p+1))=2^(a+1)*243*(∏ p ∈ T,p) at stripped
  have ker (c : ℕ) (hc : c.Prime) (hd : c ∣ 3^7) : c ∈ ({3} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  have n61 : 61 ∉ T := fun h =>
    h31 ((facts hP ker E).1 31 (by decide) (by decide) (by decide) 61 (sub h) (by decide))
  have n31 : 31 ∉ T := fun h => h31 (sub h)
  let R := insert 31 (insert 61 T)
  have hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · decide
    rcases mem_insert.mp h with rfl|h
    · decide
    exact ⟨(hP _ (sub h)).1,(hP _ (sub h)).2,fun e => h3 (e ▸ sub h)⟩
  have hb : (1+2^a)*(1+3^5)*(∏ p ∈ R,(1+p))=2*(2^a*3^5*(∏ p ∈ R,p)) := by
    have h31' : 31 ∉ insert 61 T := by simpa using n31
    simp only [R,prod_insert h31',prod_insert n61]
    simp only [Nat.add_comm 1, pow_succ 2 a] at stripped ⊢
    linarith only [stripped]
  obtain ⟨hn,hv,he,hs,_⟩ := reconstruct_upn (a:=a) (e:=5) (z:=3)
    (by have := lower_e7 hP h3 E; omega) (by decide) Nat.prime_three (by decide) hR hb
  exact ⟨_,hn,hv,he,hs⟩

/-- The relation points from a simple prime to a larger simple prime whose
successor it divides. -/
def Parent (T : Finset ℕ) (p q : ℕ) : Prop := p ∈ T ∧ q ∈ T ∧ p ∣ q+1

/-- Every prime of the stripped support is reached from the dyadic seed.
Following simple suppliers backwards gives a path from the chosen prime to the seed. -/
theorem seed_path {a : ℕ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*256*(∏ p ∈ T,(p+1))=2^(a+1)*243*(∏ p ∈ T,p))
    {q : ℕ} (hq : q ∈ T) :
    ∃ r ∈ T, r ∣ 2^a+1 ∧ Relation.ReflTransGen (Parent T) q r := by
  classical
  let A := T.filter fun p => Relation.ReflTransGen (Parent T) q p
  have ex : A.Nonempty := ⟨q,mem_filter.mpr ⟨hq,.refl⟩⟩
  let r := A.max' ex
  have mem := mem_filter.mp (show r ∈ A from max'_mem _ _)
  refine ⟨r,mem.1,?_,mem.2⟩
  have hr := hT r mem.1
  have hd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) mem.1).mul_left (2^(a+1)*243)
  rw [← E] at hd
  rcases hr.1.dvd_mul.mp hd with h|h
  · rcases hr.1.dvd_mul.mp h with hs|hf
    · exact hs
    · have hh := hr.1.dvd_of_dvd_pow (show r ∣ 2^8 from hf)
      exact (hr.2 ((Nat.prime_dvd_prime_iff_eq hr.1 Nat.prime_two).mp hh)).elim
  · obtain ⟨p,hp,div⟩ := (Prime.dvd_finsetProd_iff hr.1.prime _).mp h
    have step : Parent T r p := ⟨mem.1,hp,div⟩
    have mp : p ∈ A := mem_filter.mpr ⟨hp,mem.2.tail step⟩
    have le : p ≤ r := le_max' _ p mp
    have big := two_mul_le hr.1 hr.2 (hT p hp).1 (hT p hp).2 div
    have := hr.1.two_le
    omega
end OMA.SevenTransfer

namespace OMA.SevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

theorem seed_root_unique {a : ℕ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ T) (E : (2^a+1)*256*(∏ p ∈ T,(p+1))=2^(a+1)*243*(∏ p ∈ T,p))
    {q r s : ℕ} (rd : r ∣ 2^a+1) (sd : s ∣ 2^a+1)
    (rp : Relation.ReflTransGen (Parent T) q r) (sp : Relation.ReflTransGen (Parent T) q s) :
    r=s := by
  have ker (c : ℕ) (hc : c.Prime) (hd : c ∣ 243) : c ∈ ({3} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow (show c ∣ 3^5 from hd)))
  obtain ⟨_,_,un,terminal,_,_,_,_⟩ := facts hT ker E
  have outside {p : ℕ} (pm : p ∈ T) : p ∉ ({3} : Finset ℕ) :=
    fun h => h3 (mem_singleton.mp h ▸ pm)
  have deterministic : Relator.RightUnique (Parent T) := by
    intro p x y hx hy
    exact un p (hT p hx.1).1 (hT p hx.1).2 (outside hx.1) x hx.2.1 y hy.2.1 hx.2.2 hy.2.2
  have stop {p x : ℕ} (seed : p ∣ 2^a+1) (path : Relation.ReflTransGen (Parent T) p x) : p=x := by
    rcases path.cases_head with eq|⟨v,edge,_⟩
    · exact eq
    · exact (terminal p (hT p edge.1).1 (hT p edge.1).2 (outside edge.1)
        seed v edge.2.1 edge.2.2).elim
  exact (rp.total_of_right_unique deterministic sp).elim (stop rd) (fun h => (stop sd h).symm)

end OMA.SevenTransfer

namespace OMA.SevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

private def data : List (ℕ × ℕ) := [
  (31, 5), (61, 60), (433, 72), (487, 243), (557, 556),
  (619, 618), (743, 371), (853, 852), (929, 464), (991, 495),
  (1097, 274), (1237, 1236), (1301, 1300), (1487, 743), (1549, 1548),
  (1951, 975), (2293, 2292), (2417, 1208), (2473, 618), (2683, 2682),
  (2789, 2788), (2851, 2850), (2927, 1463), (2971, 110), (3037, 3036),
  (3049, 762), (3347, 3346), (3463, 577), (3533, 3532), (3659, 3658),
  (3719, 1859), (3967, 1983), (4091, 4090), (4153, 346), (4339, 1446),
  (4391, 2195), (4457, 1114), (4463, 2231), (4513, 47), (4649, 2324),
  (4951, 2475), (5021, 1004), (5393, 1348), (5569, 464), (5573, 5572),
  (5641, 564), (5701, 5700), (5827, 5826), (5843, 5842), (6073, 3036),
  (6199, 3099), (6221, 1244), (6323, 6322), (6343, 3171), (6571, 1314),
  (6581, 1316), (6709, 6708), (6823, 3411), (7129, 1782), (7253, 7252),
  (7687, 3843), (7793, 1948), (7873, 1312), (7927, 1321)]

private def nodes := data.map Prod.fst

private def orderCheck (q k : ℕ) : Bool :=
  decide (2 < q ∧ 0 < k ∧ 2^k % q = 1%q) &&
    k.primeFactorsList.all (fun t => 2^(k/t) % q != 1%q)

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 9000 in
private theorem orderTable : data.all (fun z => orderCheck z.1 z.2) = true := by decide +kernel

private def screened (x : ℕ) : Bool :=
  decide (x ∈ nodes ∨ x<2) ||
    [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89].any
      (fun t : ℕ => decide (1<t ∧ t<x ∧ t ∣ x))

set_option maxRecDepth 8192 in
private theorem predecessorTable : nodes.all (fun p =>
    (List.range (7933/p+1)).all (fun j =>
      screened (p*j-1))) = true := by decide +kernel

private theorem closed {p j : ℕ} (h : p ∈ nodes) (jlt : j < 7933)
    (pr : j.Prime) (dv : p ∣ j+1) : j ∈ nodes := by
  obtain ⟨m,hm⟩ := dv
  have pp : 0 < p := by
    by_contra! hn
    have : p=0 := by omega
    simp [this] at hm
  have mul : m*p ≤ 7933 := by rw [Nat.mul_comm,← hm]; omega
  have le := (Nat.le_div_iff_mul_le pp).mpr mul
  have spec := List.all_eq_true.mp (List.all_eq_true.mp predecessorTable p h) m
    (List.mem_range.mpr (by omega))
  have eq : p*m-1=j := by omega
  change screened (p*m-1) = true at spec
  rw [eq] at spec
  simp only [screened,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at spec
  rcases spec with (mem|tiny)|⟨t,_,lo,hi,div⟩
  · exact mem
  · have := pr.two_le; omega
  · rcases (Nat.dvd_prime pr).mp div with h|h <;> omega

private theorem order_constraint {q k a : ℕ} (ok : orderCheck q k = true)
    (hd : q ∣ 2^a+1) : k ∣ 2*a ∧ ¬ k ∣ a := by
  simp only [orderCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hq,hk,one⟩,checks⟩ := ok
  let _ : Fact (2<q) := ⟨hq⟩
  have cast (i : ℕ) : (2 : ZMod q)^i=1 ↔ 2^i%q = 1%q := by
    change _ ↔ 2^i ≡ 1 [MOD q]
    simpa using (ZMod.natCast_eq_natCast_iff (2^i) 1 q)
  have ord : orderOf (2 : ZMod q)=k := by
    apply orderOf_eq_of_pow_and_pow_div_prime hk ((cast k).mpr one)
    intro t ht dv eq
    have r := List.all_eq_true.mp checks t ((Nat.mem_primeFactorsList hk.ne').mpr ⟨ht,dv⟩)
    exact (bne_iff_ne.mp r) ((cast _).mp eq)
  have neg : (2 : ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    linear_combination hz
  rw [← ord]
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,neg]
    ring
  · intro ha
    exact ZMod.neg_one_ne_one (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp ha))

/-- Exponent divisors taken from the small, even and odd sieves of the
upstream exponent-seven reductions. -/
def forbidden : Finset ℕ := {10, 12, 14, 15, 16, 18, 22, 23, 26, 27, 29, 31, 34, 55, 73, 94, 103, 127, 137, 142, 149, 173, 206, 232, 239, 241, 278, 382, 502, 557, 604, 622, 674, 971, 974, 1766, 2045}

set_option maxHeartbeats 1200000 in
private theorem no_seed {q a : ℕ} (mem : q ∈ nodes)
    (sieve : ∀ d ∈ forbidden, a%(2*d) ≠ d) (hd : q ∣ 2^a+1) : False := by
  obtain ⟨⟨r,k⟩,row,eq⟩ := List.mem_map.mp mem
  change r=q at eq
  subst r
  have conditions := order_constraint (List.all_eq_true.mp orderTable _ row) hd
  simp only [data,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change 5 ∣ 2*a ∧ ¬ 5 ∣ a at conditions
    omega
  · change 60 ∣ 2*a ∧ ¬ 60 ∣ a at conditions
    have bad := sieve 10 (by decide)
    omega
  · change 72 ∣ 2*a ∧ ¬ 72 ∣ a at conditions
    have bad := sieve 12 (by decide)
    omega
  · change 243 ∣ 2*a ∧ ¬ 243 ∣ a at conditions
    omega
  · change 556 ∣ 2*a ∧ ¬ 556 ∣ a at conditions
    have bad := sieve 278 (by decide)
    omega
  · change 618 ∣ 2*a ∧ ¬ 618 ∣ a at conditions
    have bad := sieve 103 (by decide)
    omega
  · change 371 ∣ 2*a ∧ ¬ 371 ∣ a at conditions
    omega
  · change 852 ∣ 2*a ∧ ¬ 852 ∣ a at conditions
    have bad := sieve 142 (by decide)
    omega
  · change 464 ∣ 2*a ∧ ¬ 464 ∣ a at conditions
    have bad := sieve 232 (by decide)
    omega
  · change 495 ∣ 2*a ∧ ¬ 495 ∣ a at conditions
    omega
  · change 274 ∣ 2*a ∧ ¬ 274 ∣ a at conditions
    have bad := sieve 137 (by decide)
    omega
  · change 1236 ∣ 2*a ∧ ¬ 1236 ∣ a at conditions
    have bad := sieve 206 (by decide)
    omega
  · change 1300 ∣ 2*a ∧ ¬ 1300 ∣ a at conditions
    have bad := sieve 10 (by decide)
    omega
  · change 743 ∣ 2*a ∧ ¬ 743 ∣ a at conditions
    omega
  · change 1548 ∣ 2*a ∧ ¬ 1548 ∣ a at conditions
    have bad := sieve 18 (by decide)
    omega
  · change 975 ∣ 2*a ∧ ¬ 975 ∣ a at conditions
    omega
  · change 2292 ∣ 2*a ∧ ¬ 2292 ∣ a at conditions
    have bad := sieve 382 (by decide)
    omega
  · change 1208 ∣ 2*a ∧ ¬ 1208 ∣ a at conditions
    have bad := sieve 604 (by decide)
    omega
  · change 618 ∣ 2*a ∧ ¬ 618 ∣ a at conditions
    have bad := sieve 103 (by decide)
    omega
  · change 2682 ∣ 2*a ∧ ¬ 2682 ∣ a at conditions
    have bad := sieve 149 (by decide)
    omega
  · change 2788 ∣ 2*a ∧ ¬ 2788 ∣ a at conditions
    have bad := sieve 34 (by decide)
    omega
  · change 2850 ∣ 2*a ∧ ¬ 2850 ∣ a at conditions
    have bad := sieve 15 (by decide)
    omega
  · change 1463 ∣ 2*a ∧ ¬ 1463 ∣ a at conditions
    omega
  · change 110 ∣ 2*a ∧ ¬ 110 ∣ a at conditions
    have bad := sieve 55 (by decide)
    omega
  · change 3036 ∣ 2*a ∧ ¬ 3036 ∣ a at conditions
    have bad := sieve 22 (by decide)
    omega
  · change 762 ∣ 2*a ∧ ¬ 762 ∣ a at conditions
    have bad := sieve 127 (by decide)
    omega
  · change 3346 ∣ 2*a ∧ ¬ 3346 ∣ a at conditions
    have bad := sieve 239 (by decide)
    omega
  · change 577 ∣ 2*a ∧ ¬ 577 ∣ a at conditions
    omega
  · change 3532 ∣ 2*a ∧ ¬ 3532 ∣ a at conditions
    have bad := sieve 1766 (by decide)
    omega
  · change 3658 ∣ 2*a ∧ ¬ 3658 ∣ a at conditions
    have bad := sieve 31 (by decide)
    omega
  · change 1859 ∣ 2*a ∧ ¬ 1859 ∣ a at conditions
    omega
  · change 1983 ∣ 2*a ∧ ¬ 1983 ∣ a at conditions
    omega
  · change 4090 ∣ 2*a ∧ ¬ 4090 ∣ a at conditions
    have bad := sieve 2045 (by decide)
    omega
  · change 346 ∣ 2*a ∧ ¬ 346 ∣ a at conditions
    have bad := sieve 173 (by decide)
    omega
  · change 1446 ∣ 2*a ∧ ¬ 1446 ∣ a at conditions
    have bad := sieve 241 (by decide)
    omega
  · change 2195 ∣ 2*a ∧ ¬ 2195 ∣ a at conditions
    omega
  · change 1114 ∣ 2*a ∧ ¬ 1114 ∣ a at conditions
    have bad := sieve 557 (by decide)
    omega
  · change 2231 ∣ 2*a ∧ ¬ 2231 ∣ a at conditions
    omega
  · change 47 ∣ 2*a ∧ ¬ 47 ∣ a at conditions
    omega
  · change 2324 ∣ 2*a ∧ ¬ 2324 ∣ a at conditions
    have bad := sieve 14 (by decide)
    omega
  · change 2475 ∣ 2*a ∧ ¬ 2475 ∣ a at conditions
    omega
  · change 1004 ∣ 2*a ∧ ¬ 1004 ∣ a at conditions
    have bad := sieve 502 (by decide)
    omega
  · change 1348 ∣ 2*a ∧ ¬ 1348 ∣ a at conditions
    have bad := sieve 674 (by decide)
    omega
  · change 464 ∣ 2*a ∧ ¬ 464 ∣ a at conditions
    have bad := sieve 232 (by decide)
    omega
  · change 5572 ∣ 2*a ∧ ¬ 5572 ∣ a at conditions
    have bad := sieve 14 (by decide)
    omega
  · change 564 ∣ 2*a ∧ ¬ 564 ∣ a at conditions
    have bad := sieve 94 (by decide)
    omega
  · change 5700 ∣ 2*a ∧ ¬ 5700 ∣ a at conditions
    have bad := sieve 10 (by decide)
    omega
  · change 5826 ∣ 2*a ∧ ¬ 5826 ∣ a at conditions
    have bad := sieve 971 (by decide)
    omega
  · change 5842 ∣ 2*a ∧ ¬ 5842 ∣ a at conditions
    have bad := sieve 23 (by decide)
    omega
  · change 3036 ∣ 2*a ∧ ¬ 3036 ∣ a at conditions
    have bad := sieve 22 (by decide)
    omega
  · change 3099 ∣ 2*a ∧ ¬ 3099 ∣ a at conditions
    omega
  · change 1244 ∣ 2*a ∧ ¬ 1244 ∣ a at conditions
    have bad := sieve 622 (by decide)
    omega
  · change 6322 ∣ 2*a ∧ ¬ 6322 ∣ a at conditions
    have bad := sieve 29 (by decide)
    omega
  · change 3171 ∣ 2*a ∧ ¬ 3171 ∣ a at conditions
    omega
  · change 1314 ∣ 2*a ∧ ¬ 1314 ∣ a at conditions
    have bad := sieve 73 (by decide)
    omega
  · change 1316 ∣ 2*a ∧ ¬ 1316 ∣ a at conditions
    have bad := sieve 14 (by decide)
    omega
  · change 6708 ∣ 2*a ∧ ¬ 6708 ∣ a at conditions
    have bad := sieve 26 (by decide)
    omega
  · change 3411 ∣ 2*a ∧ ¬ 3411 ∣ a at conditions
    omega
  · change 1782 ∣ 2*a ∧ ¬ 1782 ∣ a at conditions
    have bad := sieve 27 (by decide)
    omega
  · change 7252 ∣ 2*a ∧ ¬ 7252 ∣ a at conditions
    have bad := sieve 14 (by decide)
    omega
  · change 3843 ∣ 2*a ∧ ¬ 3843 ∣ a at conditions
    omega
  · change 1948 ∣ 2*a ∧ ¬ 1948 ∣ a at conditions
    have bad := sieve 974 (by decide)
    omega
  · change 1312 ∣ 2*a ∧ ¬ 1312 ∣ a at conditions
    have bad := sieve 16 (by decide)
    omega
  · change 1321 ∣ 2*a ∧ ¬ 1321 ∣ a at conditions
    omega

/-- Every dyadic seed prime with a successor chain down to 31 is at least 7933
when the listed exponent obstructions hold. -/
theorem seed_prime_ge_7933 {a : ℕ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (sieve : ∀ d ∈ forbidden, a%(2*d) ≠ d)
    {r : ℕ} (path : Relation.ReflTransGen (Parent T) 31 r) (hd : r ∣ 2^a+1) :
    7933 ≤ r := by
  have track : r<7933 → r ∈ nodes := by
    clear hd
    induction path with
    | refl => exact fun _ => by decide
    | @tail p r _ step ih =>
      intro bound
      obtain ⟨hp,hr,hdiv⟩ := step
      have big := two_mul_le (hT _ hp).1 (hT _ hp).2 (hT _ hr).1 (hT _ hr).2 hdiv
      have := (hT _ hp).1.two_le
      exact closed (ih (by omega)) bound (hT _ hr).1 hdiv
  by_contra! h
  exact no_seed (track h) sieve hd

end OMA.SevenTransfer

namespace OMA.SevenTransfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2 (stripped_seven)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 (sieve_e7)

def ordinary (n : ℕ) := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
def residual (n : ℕ) := ordinary n \ {23,137,547}

private theorem no31 (a : ℕ) : ¬ 31 ∣ 2^a+1 := by
  have eq : 2^a ≡ 2^(a%5) [MOD 31] := by
    conv_lhs => rw [← Nat.mod_add_div a 5,pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (2^(a%5))).mul ((by decide : 2^5 ≡ 1 [MOD 31]).pow (a/5))
  have test : ∀ j : Fin 5, ¬ 31 ∣ 2^j.val+1 := by decide
  exact fun h => test ⟨a%5,Nat.mod_lt _ (by decide)⟩ (((eq.add (.refl 1)).dvd_iff dvd_rfl).mp h)

def FiveExcluded : Prop := ∀ {m : ℕ}, Erdos1052.IsUnitaryPerfect m →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ m ↔ p=3) → m.factorization 3=5 → False

set_option maxHeartbeats 2000000 in
private theorem exponent_sieve {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1))=2^(a+1)*3^7*(∏ p ∈ P,p)) :
    ∀ d ∈ forbidden, a%(2*d) ≠ d := by
  have small := sieve_e7 hP h3 E
  have even := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.sieve_even hP h3 E
  have odd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.sieve_odd hP h3 E
  intro d hd
  simp only [forbidden,mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small 10 (by decide) (by decide) (by decide)
  · exact small 12 (by decide) (by decide) (by decide)
  · exact small 14 (by decide) (by decide) (by decide)
  · exact small 15 (by decide) (by decide) (by decide)
  · exact small 16 (by decide) (by decide) (by decide)
  · exact small 18 (by decide) (by decide) (by decide)
  · exact small 22 (by decide) (by decide) (by decide)
  · exact small 23 (by decide) (by decide) (by decide)
  · exact small 26 (by decide) (by decide) (by decide)
  · exact small 27 (by decide) (by decide) (by decide)
  · exact small 29 (by decide) (by decide) (by decide)
  · exact small 31 (by decide) (by decide) (by decide)
  · exact small 34 (by decide) (by decide) (by decide)
  · exact small 55 (by decide) (by decide) (by decide)
  · exact small 73 (by decide) (by decide) (by decide)
  · exact small 94 (by decide) (by decide) (by decide)
  · exact small 103 (by decide) (by decide) (by decide)
  · exact small 127 (by decide) (by decide) (by decide)
  · exact small 137 (by decide) (by decide) (by decide)
  · exact small 142 (by decide) (by decide) (by decide)
  · exact small 149 (by decide) (by decide) (by decide)
  · exact small 173 (by decide) (by decide) (by decide)
  · exact small 206 (by decide) (by decide) (by decide)
  · exact small 232 (by decide) (by decide) (by decide)
  · exact small 239 (by decide) (by decide) (by decide)
  · exact small 241 (by decide) (by decide) (by decide)
  · exact even 278 (by decide +kernel)
  · exact even 382 (by decide +kernel)
  · exact even 502 (by decide +kernel)
  · exact odd 557 (by decide +kernel)
  · exact even 604 (by decide +kernel)
  · exact even 622 (by decide +kernel)
  · exact even 674 (by decide +kernel)
  · exact odd 971 (by decide +kernel)
  · exact even 974 (by decide +kernel)
  · exact even 1766 (by decide +kernel)
  · exact odd 2045 (by decide +kernel)

/-- The forced prime 31 has a unique simple supplier. A chain through the
remaining simple primes ends at a divisor of the dyadic seed. -/
theorem seven_obstruction (five : FiveExcluded) {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7) :
    31 ∣ n ∧ (∃! p, p ∈ ordinary n ∧ 31 ∣ p+1) ∧
    (∀ p ∈ ordinary n, 31 ∣ p+1 → (p=61 ∨ 433≤p) ∧ ¬ 31^2 ∣ p+1) ∧
    ∃ r ∈ residual n, r.Prime ∧ r ∣ n ∧ r ∣ 2^(padicValNat 2 n)+1 ∧
      Relation.ReflTransGen (Parent (residual n)) 31 r ∧ 7933 ≤ r ∧
      ∀ s, s ∣ 2^(padicValNat 2 n)+1 → Relation.ReflTransGen (Parent (residual n)) 31 s → s=r := by
  let a := padicValNat 2 n
  let P := ordinary n
  let T := residual n
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have lo : ¬ 2 ≤ n.factorization r := fun b =>
      hr3 ((hs r).mp ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr b⟩)
    omega
  have d3 := Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0)
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hm (by decide) simple
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  change (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1))=2^(a+1)*3^7*(∏ p ∈ P,p) at E
  have h3 : 3 ∉ P := fun hp => (mem_filter.mp hp).2 (mem_singleton_self 3)
  have m31 : 31 ∈ P := by
    by_contra missing
    obtain ⟨m,hup,_,he5,honly⟩ := transfer hP h3 missing E
    exact five hup honly he5
  have dn {p : ℕ} (mem : p ∈ P) := Nat.dvd_of_mem_primeFactors ((mem_erase.mp (mem_filter.mp mem).1).2)
  have ker (c : ℕ) (hc : c.Prime) (hd : c ∣ 3^7) : c ∈ ({3} : Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,_,un,_,_,sq,_,_⟩ := facts hP ker E
  have hw : 31 ∣ 2^(a+1)*3^7*(∏ p ∈ P,p) :=
    (Finset.dvd_prod_of_mem (fun x : ℕ => x) m31).mul_left _
  rw [← E] at hw
  have prime31 : (31:ℕ).Prime := by decide
  have supplier : ∃ p ∈ P, 31 ∣ p+1 := by
    rcases prime31.dvd_mul.mp hw with base|pr
    · exact ((prime31.dvd_mul.mp base).elim (no31 a) (by decide : ¬ 31 ∣ 1+3^7)).elim
    · exact (Prime.dvd_finsetProd_iff prime31.prime _).mp pr
  obtain ⟨p,pm,ps⟩ := supplier
  have sub : T ⊆ P := sdiff_subset
  have mt : 31 ∈ T := mem_sdiff.mpr ⟨m31,by decide⟩
  obtain ⟨r,rt,rd,chain⟩ := seed_path (a:=a) (T:=T) (fun x h => hP x (sub h)) (stripped_seven hP E) mt
  refine ⟨dn m31,⟨p,⟨pm,ps⟩,fun y hy => un 31 prime31 (by decide) (by decide) y hy.1 p pm hy.2 ps⟩,?_,
    r,rt,(hP r (sub rt)).1,dn (sub rt),rd,chain,
      seed_prime_ge_7933 (fun x hx => hP x (sub hx)) (exponent_sieve hP h3 E) chain rd,
    fun s sd sp => seed_root_unique (fun x hx => hP x (sub hx)) (fun hx => h3 (sub hx))
      (stripped_seven hP E) sd rd sp chain⟩
  intro s sm ds
  have finite_check : ∀ j : Fin 433, Nat.Prime j.val → 31 ∣ j.val+1 → j.val=61 := by decide +kernel
  exact ⟨or_iff_not_imp_right.mpr (fun hl => finite_check ⟨s,by omega⟩ (hP s sm).1 ds),
    sq 31 prime31 (by decide) (by decide) s sm⟩

end OMA.SevenTransfer
