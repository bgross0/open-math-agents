import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1
import Mathlib

/-! Restrictions from the normalized dyadic and 5-adic successors when
both distinguished exponents are twice an odd number and the dyadic successor
contains exactly one factor of five. We use the simple-prime supply and
uniqueness lemmas S_mem, S_sq and facts from the imported reduction.
Mathlib supplies quadratic reciprocity, Euler’s criterion, Dirichlet’s
theorem and the Chinese remainder theorem. -/
namespace OMA.TwoSeeds
open Finset
open R_Erdos1052_erdos_1052_R1_H2_R1 (S_sq S_mem facts)

private theorem all_one_three {D : ℕ} {P : Finset ℕ} (hs : Squarefree D)
    (h3 : D%3=1) (inside : D.primeFactors ⊆ P)
    (unique : ∀ q ∈ P, ∀ r ∈ P, 3 ∣ q+1 → 3 ∣ r+1 → q=r) :
    ∀ q ∈ D.primeFactors, q%3=1 := by
  intro q hq
  have nz (r : ℕ) (hr : r ∈ D.primeFactors) : r%3 ≠ 0 := by
    intro hzero
    have hd := (Nat.dvd_of_mod_eq_zero hzero).trans (Nat.dvd_of_mem_primeFactors hr)
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  by_contra h
  have q2 : q%3=2 := by have := nz q hq; omega
  have rest : ∀ r ∈ D.primeFactors.erase q, (r : ZMod 3) = 1 := by
    intro r hr
    obtain ⟨ne,mem⟩ := mem_erase.mp hr
    have rn := nz r mem
    have r1 : r%3=1 := by
      by_contra hn
      exact ne (unique r (inside mem) q (inside hq) (by omega) (by omega))
    exact (ZMod.natCast_eq_natCast_iff r 1 3).mpr r1
  have eq := Nat.prod_primeFactors_of_squarefree hs
  rw [← mul_prod_erase _ _ hq] at eq
  have eq' := congrArg (fun t : ℕ => (t : ZMod 3)) eq
  push_cast at eq'
  rw [prod_eq_one rest,mul_one] at eq'
  have eqm := (ZMod.natCast_eq_natCast_iff q D 3).mp eq'
  change q%3=D%3 at eqm
  omega

private theorem sq_plus_one_four {b q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ b^2+1) :
    q%4=1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have hm := ZMod.mod_four_ne_three_of_sq_eq_neg_one (show (b : ZMod q)^2 = -1 by linear_combination hzero)
  obtain ⟨k,hk⟩ := hq.odd_of_ne_two h2
  omega

/-- The product of the two normalized seeds is squarefree, and every prime
dividing it lies in the simple support and is 1 modulo 12. -/
theorem normalized_sources {u v : ℕ} {P : Finset ℕ}
    (hu : Odd u) (hv : Odd v) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^(2*u)+1)*(1+5^(2*v))*(∏ p ∈ P, (p+1)) =
      2^(2*u+1)*5^(2*v)*(∏ p ∈ P, p))
    (hf : (4^u+1).factorization 5=1) :
    let D := ((4^u+1)/5)*((25^v+1)/2)
    Squarefree D ∧ ∀ q ∈ D.primeFactors, q ∈ P ∧ q%12=1 := by
  let s := (4^u+1)/5
  let t := (25^v+1)/2
  let D := s*t
  change Squarefree D ∧ _
  have u0 : u ≠ 0 := by obtain ⟨k,hk⟩ := hu; omega
  have v0 : v ≠ 0 := by obtain ⟨k,hk⟩ := hv; omega
  have d5 : 5 ∣ 4^u+1 := Nat.dvd_of_factorization_pos (by omega : (4^u+1).factorization 5 ≠ 0)
  have es : s*5=4^u+1 := Nat.div_mul_cancel d5
  have z4 : 25^v ≡ 1 [MOD 4] := by simpa using (show 25 ≡ 1 [MOD 4] by decide).pow v
  change 25^v%4=1 at z4
  have et : t*2=25^v+1 := Nat.div_mul_cancel (by omega)
  have hpair : D ∣ (2^(2*u)+1)*(1+5^(2*v)) := by
    rw [pow_mul,pow_mul,show (2:ℕ)^2=4 by decide,show (5:ℕ)^2=25 by decide,Nat.add_comm 1,← es,← et]
    exact mul_dvd_mul (dvd_mul_right s 5) (dvd_mul_right t 2)
  have full := hpair.trans (dvd_mul_right _ (∏ p ∈ P, (p+1)))
  have even4 : 2 ∣ 4^u := (by decide : 2 ∣ 4).trans (dvd_pow_self _ u0)
  have no2s : ¬2 ∣ s := by omega
  have no2t : ¬2 ∣ t := by omega
  have no2 : ¬2 ∣ D := fun h => (Nat.prime_two.dvd_mul.mp h).elim no2s no2t
  have no5s : ¬5 ∣ s := by
    intro hd
    have d25 : 5^2 ∣ 4^u+1 := es ▸ mul_dvd_mul hd (dvd_refl 5)
    have := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by positivity)).mp d25
    omega
  have no5t : ¬5 ∣ t := by
    intro hd
    have h5 := (by decide : 5 ∣ 25).trans (dvd_pow_self _ v0)
    have hh := hd.trans (dvd_mul_right t 2)
    rw [et] at hh
    omega
  have no5 : ¬5 ∣ D := fun h => ((by decide : Nat.Prime 5).dvd_mul.mp h).elim no5s no5t
  have ker (c : ℕ) (p : c.Prime) (h : c ∣ 5^(2*v)) : c ∈ ({5} : Finset ℕ) :=
    mem_singleton.mpr <| (Nat.prime_dvd_prime_iff_eq p (by decide)).mp (p.dvd_of_dvd_pow h)
  have sqD : Squarefree D := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q pq sq
    have qd := (dvd_mul_right q q).trans sq
    exact S_sq hP ker E pq (fun heq => no2 (heq ▸ qd))
      (fun hmem => no5 (mem_singleton.mp hmem ▸ qd)) (sq.trans full)
  have ins : D.primeFactors ⊆ P := by
    intro q h
    have hd := Nat.dvd_of_mem_primeFactors h
    exact S_mem hP ker E (Nat.prime_of_mem_primeFactors h) (fun eq => no2 (eq ▸ hd))
      (fun hmem => no5 (mem_singleton.mp hmem ▸ hd)) (hd.trans full)
  have h3s : 4^u ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow u
  have h3t : 25^v ≡ 1 [MOD 3] := by simpa using (show 25 ≡ 1 [MOD 3] by decide).pow v
  change 4^u%3=1 at h3s
  change 25^v%3=1 at h3t
  have h3D : D%3=1 := by
    rw [show D=s*t from rfl,Nat.mul_mod,show s%3=1 by omega,show t%3=1 by omega]
  have un := (facts hP ker E).2.2.1 3 (by decide) (by decide) (by decide)
  refine ⟨sqD,fun q hq => ⟨ins hq,?_⟩⟩
  have three := all_one_three sqD h3D ins un q hq
  have prime := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have neq : q ≠ 2 := fun eq => no2 (eq ▸ hd)
  have four : q%4=1 := by
    rcases prime.dvd_mul.mp hd with hs | ht
    · apply sq_plus_one_four (b := 2^u) prime neq
      rw [← pow_mul,Nat.mul_comm,pow_mul,show (2:ℕ)^2=4 by decide,← es]
      exact hs.mul_right _
    · apply sq_plus_one_four (b := 5^v) prime neq
      rw [← pow_mul,Nat.mul_comm,pow_mul,show (5:ℕ)^2=25 by decide,← et]
      exact ht.mul_right _
  omega

private theorem divides_seed {b d w q : ℕ} [Fact q.Prime] (hd : d ∣ w) (hw : Odd w)
    (hval : q/2=2*d) (ch : legendreSym q (b : ℤ) = -1) :
    q ∣ (b^2)^w+1 := by
  obtain ⟨m,hm⟩ := hd
  have odd := (Nat.odd_mul.mp (hm ▸ hw)).2
  have eq := legendreSym.eq_pow q (b : ℤ)
  rw [ch,hval,pow_mul] at eq
  push_cast at eq
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hm,pow_mul,← eq,odd.neg_one_pow]
  ring

private theorem two_nonresidue {q : ℕ} [Fact q.Prime] (h : q%8=5) :
    legendreSym q 2 = -1 := by
  apply (legendreSym.eq_neg_one_iff q).mpr
  norm_num only [Int.cast_ofNat]
  rw [ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)]
  omega

private theorem five_nonresidue {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (h : q%5=2 ∨ q%5=3) :
    legendreSym q 5 = -1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=q) (by decide) hq
  change legendreSym q (5 : ℕ) = -1
  rw [hrec,legendreSym.mod 5 (q : ℤ)]
  change legendreSym 5 ((q : ℤ)%5) = -1
  rcases h with h|h
  · have hh : (q : ℤ)%5=2 := by exact_mod_cast h
    rw [hh]; norm_num
  · have hh : (q : ℤ)%5=3 := by exact_mod_cast h
    rw [hh]; norm_num

/-- Every d>1 with 3 not dividing d and 4d+1 prime is excluded as a divisor
of the dyadic half-exponent u. If 4d+1 is a nonresidue modulo 5, d is
also excluded as a divisor of the 5-adic half-exponent v. -/
theorem divisor_sieve {u v : ℕ} {P : Finset ℕ}
    (hu : Odd u) (hv : Odd v) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^(2*u)+1)*(1+5^(2*v))*(∏ p ∈ P, (p+1)) =
      2^(2*u+1)*5^(2*v)*(∏ p ∈ P, p))
    (hf : (4^u+1).factorization 5=1) {d : ℕ} (hd : 1 < d) (h3 : ¬3 ∣ d)
    (hp : (4*d+1).Prime) :
    ¬d ∣ u ∧ (((4*d+1)%5=2 ∨ (4*d+1)%5=3) → ¬d ∣ v) := by
  let q := 4*d+1
  let _ : Fact q.Prime := ⟨hp⟩
  let s := (4^u+1)/5
  let t := (25^v+1)/2
  have es : 5*s=4^u+1 := Nat.mul_div_cancel' (Nat.dvd_of_factorization_pos (by omega : (4^u+1).factorization 5 ≠ 0))
  have z4 : 25^v ≡ 1 [MOD 4] := by simpa using (show 25 ≡ 1 [MOD 4] by decide).pow v
  change 25^v%4=1 at z4
  have et : 2*t=25^v+1 := Nat.mul_div_cancel' (by omega)
  have pos : 0 < s*t := by
    have hs : 0<s := by
      have hpow : 0 < (4 : ℕ)^u := by positivity
      omega
    have hh : 0<t := by omega
    exact Nat.mul_pos hs hh
  have forbid (div : q ∣ s*t) : False := by
    have mem := Nat.mem_primeFactors.mpr ⟨hp,div,pos.ne'⟩
    have res := ((normalized_sources hu hv hP E hf).2 q mem).2
    dsimp [q] at res; omega
  have nq2 : ¬q ∣ 2 := by intro h; have := Nat.le_of_dvd (by decide) h; dsimp [q] at this; omega
  have nq5 : ¬q ∣ 5 := by intro h; have := Nat.le_of_dvd (by decide) h; dsimp [q] at this; omega
  have half : q/2=2*d := by dsimp [q]; omega
  constructor
  · intro div
    have od : Odd d := by obtain ⟨w,hw⟩ := div; exact (Nat.odd_mul.mp (hw ▸ hu)).1
    have mod8 : q%8=5 := by obtain ⟨k,hk⟩ := od; dsimp [q]; omega
    have hseed := divides_seed (b:=2) (q:=q) div hu half (two_nonresidue mod8)
    change q ∣ 4^u+1 at hseed
    rw [← es] at hseed
    exact forbid (((hp.dvd_mul.mp hseed).resolve_left nq5).mul_right _)
  · intro nres div
    have hseed := divides_seed (b:=5) (q:=q) div hv half (five_nonresidue (by dsimp [q]; omega : q ≠ 2) nres)
    change q ∣ 25^v+1 at hseed
    rw [← et] at hseed
    exact forbid (((hp.dvd_mul.mp hseed).resolve_left nq2).mul_left _)

/-- Dirichlet's theorem supplies arbitrarily large simultaneous exclusions
coprime to any prescribed positive modulus. Thus a finite list of previously
excluded divisors greater than one cannot subsume this sieve. -/
theorem rough_exclusions (M cutoff : ℕ) (hM : 0 < M) :
    ∃ d > cutoff, d.Coprime M ∧ d%30=19 ∧ (4*d+1).Prime := by
  let T := M.primeFactors.erase 3
  let K := ∏ p ∈ T, p
  let L := 40*K
  have kpos : 0 < K := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).pos
  have l3 : ¬3 ∣ L := by
    intro hd
    have k3 := ((by decide : Nat.Prime 3).dvd_mul.mp hd).resolve_left (by decide : ¬3 ∣ 40)
    obtain ⟨p,hp,hdiv⟩ := ((by decide : Nat.Prime 3).prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp k3
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3)
      (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2)).mp hdiv
    exact (mem_erase.mp hp).1 eq.symm
  have lpos : 40 ≤ L := by dsimp [L]; omega
  let R := 2*L^2-3
  have rid : R+3=2*L^2 := Nat.sub_add_cancel (by nlinarith : 3 ≤ 2*L^2)
  have r3 : R%3=2 := by
    have hsq : L^2%3=1 := by
      rw [Nat.pow_mod]
      rcases (by omega : L%3=1 ∨ L%3=2) with h|h <;> rw [h]
    omega
  have many : L ∣ R+3 := by rw [rid,pow_two]; exact (dvd_mul_right L L).mul_left _
  have cop : R.Coprime (3*L) := by
    apply Nat.coprime_of_dvd
    intro p hp pr hd
    rcases hp.dvd_mul.mp hd with p3 | pl
    · have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp p3
      subst p; omega
    · have p3 := (Nat.dvd_add_right pr).mp (pl.trans many)
      have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp p3
      exact l3 (eq ▸ pl)
  obtain ⟨q,hq,prime,mod⟩ := Nat.forall_exists_prime_gt_and_modEq (4*cutoff+8) (by positivity : 3*L≠0) cop
  have lq : L ∣ q+3 := ((mod.of_dvd (dvd_mul_left L 3)).add (Nat.ModEq.refl 3)).dvd_iff dvd_rfl |>.mpr many
  have q3 := (mod.of_dvd (dvd_mul_right 3 L)).trans (show R ≡ 2 [MOD 3] from r3)
  change q%3=2 at q3
  have q40 := (dvd_mul_right 40 K).trans lq
  let d := q/4
  have qid : 4*d+1=q := by dsimp [d]; omega
  refine ⟨d,by omega,?_,by omega,qid ▸ prime⟩
  apply Nat.coprime_of_dvd
  intro p hp pd pm
  by_cases eq : p=3
  · subst p; omega
  · have member : p ∈ T := mem_erase.mpr ⟨eq,Nat.mem_primeFactors.mpr ⟨hp,pm,hM.ne'⟩⟩
    have pk : p ∣ K := dvd_prod_of_mem (fun p : ℕ => p) member
    have pq := (pk.trans (dvd_mul_left K 40)).trans lq
    have p4d : p ∣ 4*d := pd.mul_left _
    have p4 : p ∣ 4 := (Nat.dvd_add_right p4d).mp (by simpa [← qid,Nat.add_assoc] using pq)
    have ppow : p ∣ 2^2 := p4
    have eq2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow ppow)
    subst p; omega

private theorem congruence_block (M r : ℕ) (hM : 0<M) (k : ℕ) :
    ∃ T z : ℕ, 0<T ∧ M ∣ T ∧ z ≡ r [MOD M] ∧
      ∀ i<k, ∃ d>1, d ∣ T ∧ d ∣ z+i*M ∧ d.Coprime M ∧ d%30=19 ∧ (4*d+1).Prime := by
  induction k with
  | zero => exact ⟨M,r,hM,dvd_refl _,Nat.ModEq.refl _,by simp⟩
  | succ k ih =>
    obtain ⟨T,z,hT,mT,zr,covered⟩ := ih
    obtain ⟨d,hd,co,cl,pr⟩ := rough_exclusions T 1 hT
    let offset := k*M
    let b := d*(offset+1)-offset
    have big : offset ≤ d*(offset+1) := by nlinarith
    have sum : b+offset = d*(offset+1) := Nat.sub_add_cancel big
    obtain ⟨y,yz,yb⟩ := Nat.chineseRemainder co.symm z b
    refine ⟨T*d,y,Nat.mul_pos hT (by omega),mT.trans (dvd_mul_right _ _),
      (yz.of_dvd mT).trans zr,?_⟩
    intro i hi
    by_cases eq : i=k
    · subst i
      have yy := yb.add (Nat.ModEq.refl offset)
      rw [sum] at yy
      have dy := (yy.dvd_iff dvd_rfl).mpr (dvd_mul_right d _)
      exact ⟨d,hd,dvd_mul_left d T,dy,co.of_dvd_right mT,cl,pr⟩
    · obtain ⟨f,hf,ft,fd,c,res,prime⟩ := covered i (by omega)
      have same := (yz.of_dvd ft).add (Nat.ModEq.refl (i*M))
      exact ⟨f,hf,ft.trans (dvd_mul_right _ _),(same.dvd_iff dvd_rfl).mpr fd,c,res,prime⟩

/-- Every progression contains arbitrarily far out runs of any prescribed
length in which each entry has a sieve obstruction coprime to the step. -/
theorem exclusion_blocks (M r k cutoff : ℕ) (hM : 0<M) :
    ∃ x>cutoff, x ≡ r [MOD M] ∧ ∀ i<k,
      ∃ d>1, d ∣ x+i*M ∧ d.Coprime M ∧ d%30=19 ∧ (4*d+1).Prime := by
  obtain ⟨T,z,hT,mT,zr,cover⟩ := congruence_block M r hM k
  let x := z+(cutoff+1)*T
  have same : x ≡ z [MOD T] := by simp [x,Nat.ModEq,Nat.add_mod]
  have high : cutoff<x := by dsimp [x]; nlinarith [Nat.mul_le_mul_left (cutoff+1) (by omega : 1≤T)]
  refine ⟨x,high,(same.of_dvd mT).trans zr,?_⟩
  intro i hi
  obtain ⟨d,hd,dt,dy,c,res,p⟩ := cover i hi
  have eq := (same.of_dvd dt).add (Nat.ModEq.refl (i*M))
  exact ⟨d,hd,(eq.dvd_iff dvd_rfl).mpr dy,c,res,p⟩

/-- None of the entries in these blocks can be either half-exponent of a
model of the balance equation, for any values of the other parameters. -/
theorem gaps_in_half_exponents (M r k cutoff : ℕ) (hM : 0<M) :
    ∃ x>cutoff, x ≡ r [MOD M] ∧ ∀ i<k, ∀ u v : ℕ, ∀ P : Finset ℕ,
      Odd u → Odd v → (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (2^(2*u)+1)*(1+5^(2*v))*(∏ p ∈ P, (p+1)) = 2^(2*u+1)*5^(2*v)*(∏ p ∈ P, p) →
      (4^u+1).factorization 5=1 → x+i*M ≠ u ∧ x+i*M ≠ v := by
  obtain ⟨x,high,res,covers⟩ := exclusion_blocks M r k cutoff hM
  refine ⟨x,high,res,?_⟩
  intro i hi u v P hu hv hP E hf
  obtain ⟨d,hd,hit,_,cl,p⟩ := covers i hi
  have bad := divisor_sieve hu hv hP E hf hd (by omega) p
  exact ⟨fun eq => bad.1 (eq ▸ hit), fun eq => bad.2 (Or.inl (by omega)) (eq ▸ hit)⟩

/-- The gap statement in the original parameters of the repeated-five
balance equation. The other hypotheses of the desk's H2 are unnecessary. -/
theorem gaps_in_original_parameters (M r k cutoff : ℕ) (hM : 0<M) :
    ∃ x>cutoff, x ≡ r [MOD M] ∧ ∀ i<k, ∀ a e : ℕ, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) → e%4=2 →
      (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p) →
      (2^a+1).factorization 5=1 → x+i*M ≠ a/2 ∧ x+i*M ≠ e/2 := by
  obtain ⟨x,hx,hr,hg⟩ := gaps_in_half_exponents M r k cutoff hM
  refine ⟨x,hx,hr,?_⟩
  intro i hi a e P hP he E hf
  have h5 := Nat.dvd_of_factorization_pos (by omega : (2^a+1).factorization 5 ≠ 0)
  have two : 2^a ≡ 2^(a%4) [MOD 5] := by
    conv_lhs => rw [← Nat.mod_add_div a 4,pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (2^(a%4))).mul ((by decide : 2^4 ≡ 1 [MOD 5]).pow (a/4))
  have hd := ((two.add (Nat.ModEq.refl 1)).dvd_iff dvd_rfl).mp h5
  have clas : ∀ j : Fin 4, 5 ∣ 2^j.val+1 → j.val=2 := by decide
  have ha := clas ⟨a%4,Nat.mod_lt _ (by decide)⟩ hd
  change a%4=2 at ha
  have au : 2*(a/2)=a := by omega
  have ev : 2*(e/2)=e := by omega
  apply hg i hi (a/2) (e/2) P ⟨a/4,by omega⟩ ⟨e/4,by omega⟩ hP
  · simpa only [au,ev] using E
  · rwa [show (4:ℕ)=2^2 by decide,← pow_mul,au]

end OMA.TwoSeeds
