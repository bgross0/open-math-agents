import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! # Removing a prime seed factor in the exact odd core 3⁷

The support balance, prime membership and lower bound are from the merged
Erdős 1052 reductions. The reconstruction of a unitary perfect number from
a support balance is from @mijuny, PR 80674. The shift below chooses the
same odd core and erases precisely one simple prime.
-/
namespace OMA.SevenDescent
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 (lower_e7)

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

/-- The primality conditions and unitary Euler product at the indicated exponent. -/
structure Balance (a : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3
  equation : (2^a+1)*(1+3^7)*(∏ p ∈ P,(p+1)) = 2^(a+1)*3^7*(∏ p ∈ P,p)

def Realized (a : ℕ) : Prop :=
  ∃ n, Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n=a ∧ n.factorization 3=7 ∧
    ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3

theorem balance_of_realized {a : ℕ} (h : Realized a) : ∃ P, Balance a P := by
  obtain ⟨n,up,rfl,he,only⟩ := h
  have simple : ∀ r ∈ n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr _ hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have lo : ¬ 2≤n.factorization r := fun t =>
      hr3 ((only r).mp ⟨pr,by assumption,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr t⟩)
    omega
  have d3 := Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0)
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,up.2.ne'⟩
  obtain ⟨hp,E⟩ := kernel_balance_one up m3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two,he] at E
  exact ⟨_,⟨fun p m => ⟨(hp p m).1,(hp p m).2,
    fun eq => (mem_filter.mp m).2 (mem_singleton.mpr eq)⟩,E⟩⟩

theorem Balance.lower {a : ℕ} {P : Finset ℕ} (h : Balance a P) : 262≤a :=
  lower_e7 (fun p m => ⟨(h.primes p m).1,(h.primes p m).2.1⟩)
    (fun m => (h.primes 3 m).2.2 rfl) h.equation

theorem Balance.realized {a : ℕ} {P : Finset ℕ} (h : Balance a P) : Realized a := by
  have eqn : (1+2^a)*(1+3^7)*(∏ p ∈ P,(1+p)) = 2*(2^a*3^7*(∏ p ∈ P,p)) := by
    have e := h.equation
    simp only [Nat.add_comm 1, pow_succ 2 a] at e ⊢
    linarith only [e]
  obtain ⟨up,hv,ht,hs,_⟩ := reconstruct_upn (a:=a) (z:=3) (e:=7) (R:=P)
    (by have := h.lower; omega) (by decide) Nat.prime_three (by decide) h.primes eqn
  exact ⟨_,up,hv,ht,hs⟩

/-- In a seed of the form c*Q with c+1=2^k, cancellation of the prime Q
lowers the dyadic exponent by k, preserving the complete support balance. -/
theorem Balance.erase_seed {b k q c : ℕ} {P : Finset ℕ} (h : Balance (b+k) P)
    (prime : q.Prime) (large : 3<q) (hc : c+1=2^k) (seed : 2^(b+k)+1=c*q) :
    q∈P ∧ Balance b (P.erase q) := by
  have kernel (r : ℕ) (pr : r.Prime) (d : r∣3^7) : r∈({3}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))
  have mem := (facts (fun p m=> ⟨(h.primes p m).1,(h.primes p m).2.1⟩) kernel h.equation).2.1
    q prime (by omega) (by simpa using (show q≠3 by omega)) (seed ▸ dvd_mul_left q c)
  refine ⟨mem,⟨fun p m => h.primes p (mem_of_mem_erase m),?_⟩⟩
  have E := h.equation
  rw [← mul_prod_erase P (fun p=>p+1) mem, ← mul_prod_erase P (fun p=>p) mem,seed] at E
  have shift : c*(q+1)=2^k*(2^b+1) := by
    rw [pow_add] at seed
    nlinarith only [seed,hc]
  have power : 2^(b+k+1)=(2:ℕ)^k*2^(b+1) := by rw [←pow_add]; congr 1; omega
  rw [power] at E
  have eqn : q*((c*(q+1))*(1+3^7)*(∏ p ∈ P.erase q,(p+1))) =
       q*(2^k*(2^(b+1)*3^7*(∏ p ∈ P.erase q,p))) := by
    convert E using 1 <;> ring
  rw [shift] at eqn
  have cancelled := Nat.eq_of_mul_eq_mul_left prime.pos eqn
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^k)
  convert cancelled using 1
  ring

/-- A prime cofactor of three produces a second genuine unitary perfect
number at the dyadic exponent two places below the first. -/
theorem prime_cofactor_descent {b q : ℕ} (h : Realized (b+2))
    (prime : q.Prime) (seed : 2^(b+2)+1=3*q) : Realized b := by
  obtain ⟨P,hP⟩ := balance_of_realized h
  have lb := hP.lower
  have pow : (2:ℕ)^4≤2^(b+2) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (hP.erase_seed prime (by omega) (by decide : 3+1=2^2) seed).2.realized


/-- The Wagstaff cofactor for an odd exponent. -/
def W (a : ℕ) := (2^a+1)/3

theorem wagstaff_eq {a : ℕ} (odd : Odd a) : 2^a+1=3*W a := by
  have dv : 3 ∣ 2^a+1 := by
    simpa using odd.nat_add_dvd_pow_add_pow 2 1
  exact (Nat.mul_div_cancel' dv).symm

/-- The existing prime-exponent criterion for the core 3⁷. -/
def OddCriterion : Prop := ∀ {a : ℕ}, Realized a → Odd a → a.Prime

theorem twin_exponents (criterion : OddCriterion) {b : ℕ}
    (h : Realized (b+2)) (odd : Odd b) (prime : (W (b+2)).Prime) :
    Realized b ∧ (b+2).Prime ∧ b.Prime ∧ b%6=5 := by
  have odd' : Odd (b+2) := by obtain ⟨u,hu⟩ := odd; exact ⟨u+1,by omega⟩
  have smaller := prime_cofactor_descent h prime (wagstaff_eq odd')
  have high := criterion h odd'
  have low := criterion smaller odd
  obtain ⟨P,hP⟩ := balance_of_realized smaller
  have lb := hP.lower
  have no3 (r : ℕ) (pr : r.Prime) (big : 3<r) : ¬ 3∣r := by
    intro dv
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp dv
    omega
  have u := no3 _ high (by omega)
  have v := no3 _ low (by omega)
  have parity := Nat.odd_iff.mp odd
  have mod1 : b%6≠1 := fun t => u ⟨2*(b/6)+1,by omega⟩
  have mod3 : b%6≠3 := fun t => v ⟨2*(b/6)+1,by omega⟩
  have oddR : (b%6)%2=1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣6)]
  exact ⟨smaller,high,low,by omega⟩

theorem exclude_double (criterion : OddCriterion) {b : ℕ}
    (h : Realized (b+4)) (odd : Odd b) :
    ¬ ((W (b+4)).Prime ∧ (W (b+2)).Prime) := by
  rintro ⟨q,r⟩
  have odd' : Odd (b+2) := by obtain ⟨u,hu⟩ := odd; exact ⟨u+1,by omega⟩
  obtain ⟨smaller,_,_,hi⟩ := twin_exponents criterion (b:=b+2) h odd' q
  obtain ⟨_,_,_,lo⟩ := twin_exponents criterion smaller odd r
  omega

end OMA.SevenDescent
