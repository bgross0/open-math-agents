import Mathlib
noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev DCh (q : ℕ) := DirichletCharacter ℂ q
namespace MaynardH2
open Finset Real Filter
open scoped Classical
def primeLog (n:ℕ):ℝ:= if n.Prime then realLog n else 0
def thetaAP (x:ℝ) (q a:ℕ):ℝ :=
 ∑ p ∈ (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]), realLog p
def apError (x:ℝ) (q a:ℕ):ℝ :=
 |thetaAP x q a-x/(q.totient:ℝ)|
def coprimeResidues (q:ℕ):Finset ℕ :=
 (rangeF (q+2)).filter (fun a => a.Coprime q)
lemma coprimeResidues_nonempty (q:ℕ):(coprimeResidues q).Nonempty :=
 ⟨1, mem_filter.mpr ⟨mem_rangeF.mpr (by omega), Nat.coprime_one_left _⟩⟩
def worstErr (x:ℝ) (q:ℕ):ℝ :=
 ((coprimeResidues q).image (apError x q)).max'
   ((coprimeResidues_nonempty q).image _)
lemma exists_worst_ap_residue (x:ℝ) (q:ℕ) :
   ∃ a:ℕ, a.Coprime q ∧ worstErr x q = apError x q a:= by
 have h:= Finset.max'_mem ((coprimeResidues q).image (apError x q))
   ((coprimeResidues_nonempty q).image _)
 obtain ⟨a, ha, he⟩:= mem_imageF.mp h
 exact ⟨a, (mem_filter.mp ha).2, he.symm⟩
lemma worstAPError_nonneg (x:ℝ) (q:ℕ):0 ≤ worstErr x q:= by
 obtain ⟨a, -, ha⟩:= exists_worst_ap_residue x q
 exact ha ▸ abs_nonneg _
lemma apError_le_worst {x:ℝ} {q a:ℕ} (hq:0 < q) (ha:a.Coprime q) :
   apError x q a ≤ worstErr x q:= by
 have hcop:(a % q).Coprime q:= by
   change Nat.gcd (a % q) q = 1
   rw [← Nat.gcd_rec, Nat.gcd_comm]
   exact ha
 have hamem:a % q ∈ coprimeResidues q :=
   mem_filter.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)), hcop⟩
 have he:apError x q (a % q) = apError x q a:= by
   unfold apError thetaAP
   have hsets:((rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a % q [MOD q])) =
       (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]):= by
     ext p
     simp only [mem_filter]
     change (_ ∧ _ ∧ p % q = (a % q) % q) ↔ (_ ∧ _ ∧ p % q = a % q)
     rw [Nat.mod_mod]
   rw [hsets]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hamem)
def HasBombieriVinogradov:Prop :=
 ∀ A:ℝ, 0 < A → ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x →
   ∀ a:ℕ → ℕ, (∀ q, (a q).Coprime q) →
     ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, apError x q (a q)
       ≤ C*x/realLog x^A
lemma sum_worstAPError {hbv:HasBombieriVinogradov} {A:ℝ} (hA:0 < A) :
   ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x → ∀ Q:ℕ, Q ≤ ⌊sqrtR x/realLog x^B⌋₊ →
     ∑ q ∈ IccF 1 Q, worstErr x q ≤ C*x/realLog x^A:= by
 obtain ⟨B, C, h⟩:= hbv A hA
 refine ⟨B, C, fun x hx Q hQ => ?_⟩
 choose a ha he using (exists_worst_ap_residue x)
 have hsum:= h x hx a ha
 calc
   _ ≤ ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, worstErr x q :=
     sum_le_sum_of_subset_of_nonneg
       (fun q hq => memIccF.mpr ⟨(memIccF.mp hq).1, (memIccF.mp hq).2.trans hQ⟩)
       (fun q _ _ => worstAPError_nonneg x q)
   _ ≤ _:= by simp_rw [he]; exact hsum
lemma thetaAP_interval {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y)
   (q a c:ℕ) :
   (∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), primeLog (n+c)) =
     thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c):= by
 classical
 let P:ℕ → Prop:= fun p => p.Prime ∧ p ≡ a+c [MOD q]
 let I:= (IocF (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:= ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).filter
   (fun n => (n+c).Prime)
 have he:(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), primeLog (n+c)) =
     ∑ n ∈ S, realLog ((n+c:ℕ):ℝ):= by simp only [S, sum_filter, primeLog]
 rw [he]
 have hbij:(∑ n ∈ S, realLog ((n+c:ℕ):ℝ)) = ∑ p ∈ I, realLog p:= by
   refine sum_nbij' (fun n => n+c) (fun p => p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases mem_filter.mp hn with ⟨hn, hprime⟩
     rcases mem_filter.mp hn with ⟨hn, ha⟩
     rcases memIocF.mp hn with ⟨hl, hu⟩
     exact mem_filter.mpr ⟨memIocF.mpr ⟨by omega, by omega⟩,
       hprime, ha.add_right c⟩
   · intro p hp
     obtain ⟨hi, hprime, ha⟩:= mem_filter.mp hp
     obtain ⟨hl, hu⟩:= memIocF.mp hi
     have hpc:p-c+c = p:= by omega
     have hmod:p-c ≡ a [MOD q]:= ModEq.add_right_cancel' c (hpc.symm ▸ ha)
     exact mem_filter.mpr ⟨mem_filter.mpr
       ⟨memIocF.mpr ⟨by omega, by omega⟩, hmod⟩, hpc.symm ▸ hprime⟩
   · intro n _
     omega
   · intro p hp
     have hl:= (memIocF.mp (mem_filter.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [hbij, thetaAP, thetaAP, Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans hxy)]
 let B:= (rangeF (⌊x⌋₊+c+1)).filter P
 let A:= (rangeF (⌊y⌋₊+c+1)).filter P
 change _ = (∑ p ∈ A, realLog p)-∑ p ∈ B, realLog p
 have huu:= floor_mono hxy
 have hu:B ∪ I = A:= by
   ext n
   simp only [B, I, A, mem_unionF, mem_filter, mem_rangeF, memIocF]
   constructor
   · rintro (⟨hl, hp⟩ | ⟨⟨_, hr⟩, hp⟩)
     · exact ⟨by omega, hp⟩
     · exact ⟨by omega, hp⟩
   · rintro ⟨hh, hp⟩
     by_cases h:n ≤ ⌊x⌋₊+c
     · exact Or.inl ⟨by omega, hp⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
 have hd:Disjoint B I:= by
   apply disjoint_leftF.mpr
   intro p hp hp'
   have hl:= mem_rangeF.mp (mem_filter.mp hp).1
   have hr:= (memIocF.mp (mem_filter.mp hp').1).1
   omega
 rw [← hu, sum_union hd, add_sub_cancel_left]
lemma primeResidueInterval_error {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), primeLog (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     worstErr (y+c) q+worstErr (x+c) q:= by
 rw [thetaAP_interval hx hxy]
 have he:thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):= by
   rw [sub_div, add_div, add_div]
   ring
 rw [he]
 have htri:= abs_sub_le
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at htri
 exact htri.trans (add_le_add (apError_le_worst hq ha) (apError_le_worst hq ha))
end MaynardH2

/-! A uniform modulus cutoff for shifted endpoints in the GPY estimate.
This is an auxiliary lemma, not a complete catalogue solution. -/

open Filter Real
open scoped Topology

namespace SprintGPY

theorem eventual_uniform_cutoff (θ B : ℝ) (hθ : θ < 1 / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, (N : ℝ) ≤ t → t ≤ 3 * (N : ℝ) →
      ⌊(N : ℝ) ^ (max θ 0)⌋₊ ≤ ⌊Real.sqrt t / (Real.log t) ^ B⌋₊ := by
  let r : ℝ := max θ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hrhalf : r < 1 / 2 := max_lt hθ (by norm_num)
  have hd : 0 < 1 / 2 - r := sub_pos.mpr hrhalf
  have hsmall : ∀ᶠ t : ℝ in atTop, (Real.log t) ^ B ≤ t ^ (1 / 2 - r) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop B hd).bound
      (by norm_num : (0 : ℝ) < 1), eventually_ge_atTop (2 : ℝ)] with t ht ht2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) B),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) (1 / 2 - r)), one_mul] using ht
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  have hNT : ∀ᶠ N : ℕ in atTop, T ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)
  filter_upwards [hNT, eventually_ge_atTop (3 : ℕ)] with N hN hN3
  intro t hNt _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have ht2 : (2 : ℝ) < t := by linarith
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  apply Nat.floor_mono
  apply (Real.rpow_le_rpow hN0 hNt hr).trans
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog B)).mpr
  calc
    t ^ r * (Real.log t) ^ B ≤ t ^ r * t ^ (1 / 2 - r) :=
      mul_le_mul_of_nonneg_left (hT t (hN.trans hNt)) (Real.rpow_nonneg ht0.le _)
    _ = Real.sqrt t := by
      rw [← Real.rpow_add ht0, show r + (1 / 2 - r) = (1 / 2 : ℝ) by ring,
        ← Real.sqrt_eq_rpow]

end SprintGPY

namespace GPYAdapter
open Finset Real Filter MaynardH2
open scoped Classical Topology
lemma thetaAP_one (x : ℝ) : thetaAP x 1 1 = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc]
  unfold thetaAP
  have hs : range (⌊x⌋₊ + 1) = Icc 0 ⌊x⌋₊ := by ext p; simp
  simp only [hs, Nat.modEq_one, and_true]
lemma theta_error_le (x : ℝ) : |Chebyshev.theta x - x| ≤ worstErr x 1 := by
  have h := apError_le_worst (x:=x) (q:=1) (a:=1) (by omega) (by simp)
  simpa only [apError, thetaAP_one, Nat.totient_one, Nat.cast_one, div_one] using h

def centerError (N : ℕ) : ℝ := worstErr (2*(N:ℝ)) 1 + worstErr (N:ℝ) 1
def uniformError (N q : ℕ) : ℝ :=
  (∑ a ∈ range (⌊log (N:ℝ)⌋₊+1), (worstErr (2*(N:ℝ)+a) q + worstErr ((N:ℝ)+a) q)) +
    centerError N / (q.totient:ℝ)
lemma center_nonneg (N:ℕ) : 0≤centerError N := add_nonneg (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)
lemma uniform_nonneg (N q:ℕ) : 0≤uniformError N q := by
  unfold uniformError
  exact add_nonneg (sum_nonneg fun _ _=>add_nonneg (worstAPError_nonneg _ _) (worstAPError_nonneg _ _)) (div_nonneg (center_nonneg _) (Nat.cast_nonneg _))
lemma center_bound (N:ℕ) : |Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ)-(N:ℝ)| ≤ centerError N := by
  have he : Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ)-(N:ℝ) =
    (Chebyshev.theta (2*(N:ℝ))-2*(N:ℝ))-(Chebyshev.theta (N:ℝ)-(N:ℝ)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (theta_error_le _) (theta_error_le _))
lemma shifted_bound {N q c a : ℕ} (hq:0<q) (ha:a≤⌊log (N:ℝ)⌋₊) (hc:Nat.Coprime (c+a) q) :
    |(∑ n ∈ (Ioc N (2*N)).filter (fun n=>(n+a).Prime ∧ n%q=c%q), log ((n+a:ℕ):ℝ)) -
      (Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ))/(q.totient:ℝ)| ≤ uniformError N q := by
  have hi := primeResidueInterval_error (x:=(N:ℝ)) (y:=2*(N:ℝ)) (by positivity) (by nlinarith [show (0:ℝ)≤N from Nat.cast_nonneg N]) hq hc
  have hs : (∑ n ∈ (Ioc N (2*N)).filter (fun n=>(n+a).Prime ∧ n%q=c%q), log ((n+a:ℕ):ℝ)) =
    ∑ n ∈ (Ioc N (2*N)).filter (fun n=>n ≡ c [MOD q]), primeLog (n+a) := by
    simp_rw [sum_filter, primeLog, Nat.ModEq]
    apply sum_congr rfl
    intro n hn
    by_cases hp:(n+a).Prime <;> by_cases hm:n%q=c%q <;> simp [hp,hm]
  have hf : ⌊2*(N:ℝ)⌋₊ = 2*N := by rw [show 2*(N:ℝ)=((2*N:ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast]
  rw [Nat.floor_natCast, hf, show 2*(N:ℝ)-(N:ℝ)=(N:ℝ) by ring] at hi
  rw [hs]
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hb : |(N:ℝ)/(q.totient:ℝ) - (Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ))/(q.totient:ℝ)| ≤ centerError N/(q.totient:ℝ) := by
    rw [←sub_div,abs_div,abs_of_pos hφ]
    apply div_le_div_of_nonneg_right _ hφ.le
    simpa only [abs_sub_comm] using center_bound N
  have ht := abs_sub_le (∑ n ∈ (Ioc N (2*N)).filter (fun n=>n ≡ c [MOD q]), primeLog (n+a))
    ((N:ℝ)/(q.totient:ℝ)) ((Chebyshev.theta (2*(N:ℝ))-Chebyshev.theta (N:ℝ))/(q.totient:ℝ))
  apply (ht.trans (add_le_add hi hb)).trans
  unfold uniformError
  apply add_le_add _ le_rfl
  exact Finset.single_le_sum (fun (b:ℕ) _=>add_nonneg (worstAPError_nonneg (2*(N:ℝ)+b) q) (worstAPError_nonneg ((N:ℝ)+b) q)) (show a∈range (⌊log (N:ℝ)⌋₊+1) from mem_range.mpr (by omega))
end GPYAdapter
namespace GPYAdapter
open Finset Real Filter MaynardH2
open scoped Classical Topology
lemma sum_uniform_bound (N Q:ℕ) (R:ℝ) (hR:0≤R) (hL:1≤log (N:ℝ))
    (hpoint:∀ a∈range (⌊log (N:ℝ)⌋₊+1),
      (∑q∈Icc 1 Q,(worstErr (2*(N:ℝ)+a) q + worstErr ((N:ℝ)+a) q))≤2*R)
    (hc:centerError N≤2*R)
    (hphi:(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤4*(log (N:ℝ))^2) :
    (∑q∈Icc 1 Q,uniformError N q)≤12*R*(log (N:ℝ))^2 := by
  have hs:(∑q∈Icc 1 Q,∑a∈range (⌊log (N:ℝ)⌋₊+1),
      (worstErr (2*(N:ℝ)+a) q + worstErr ((N:ℝ)+a) q)) ≤ 4*R*log (N:ℝ) := by
    rw [sum_comm]
    calc
      _ ≤ ∑_a∈range (⌊log (N:ℝ)⌋₊+1),2*R := sum_le_sum hpoint
      _ = ((⌊log (N:ℝ)⌋₊:ℝ)+1)*(2*R) := by simp
      _ ≤ _ := by have hf:=Nat.floor_le (show 0≤log (N:ℝ) by linarith); nlinarith
  have hc' : (∑q∈Icc 1 Q,centerError N/(q.totient:ℝ)) ≤8*R*(log (N:ℝ))^2 := by
    calc
      _ = centerError N*(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ)) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ ≤ (2*R)*(4*(log (N:ℝ))^2) := mul_le_mul hc hphi (sum_nonneg fun _ _=>by positivity) (by positivity)
      _ = _ := by ring
  simp only [uniformError,sum_add_distrib]
  simp only [sum_add_distrib] at hs
  have hL2 : log (N:ℝ)≤(log (N:ℝ))^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hL2 (show 0≤4*R by positivity)]

lemma eventual_uniform_sum (hbv:HasBombieriVinogradov)
    (phiBound:∀Q:ℕ,(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2)
    (harmBound:∀Q N:ℕ,Q≤N→1≤log (N:ℝ)→(harmonic Q:ℝ)≤2*log (N:ℝ))
    (θ A:ℝ) (hθ:θ<1/2) (hA:0<A) :
    ∃ C>0,∀ᶠ N:ℕ in atTop,
      (∑q∈Icc 1 ⌊(N:ℝ)^θ⌋₊,uniformError N q)≤C*(N:ℝ)/(log (N:ℝ))^A := by
  obtain ⟨b,C,hbv'⟩:=sum_worstAPError (hbv:=hbv) (show 0<A+4 by linarith)
  let M:=max C 1
  have hM:0<M:=lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨36*M,by positivity,?_⟩
  have hlog:∀ᶠ N:ℕ in atTop,1≤log (N:ℝ):=(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [SprintGPY.eventual_uniform_cutoff θ b hθ,hlog,eventually_ge_atTop (3:ℕ)] with N hcut hL hN
  have hN3:(3:ℝ)≤N:=by exact_mod_cast hN
  have hN1:(1:ℝ)≤N:=by linarith
  have hN0:(0:ℝ)<N:=by linarith
  have hL0:0<log (N:ℝ):=by linarith
  let K:=⌊(N:ℝ)^(max θ 0)⌋₊
  let Q:=⌊(N:ℝ)^θ⌋₊
  let R:=3*M*(N:ℝ)/(log (N:ℝ))^(A+4)
  have hR:0≤R:=by dsimp [R]; positivity
  have hQK:Q≤K:=Nat.floor_mono (rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _))
  have hKN:K≤N:=by
    have hp:(N:ℝ)^(max θ 0)≤N:=by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1 (show max θ 0≤1 by exact max_le (by linarith) (by norm_num))
    have hf:(K:ℝ)≤N:=(Nat.floor_le (rpow_nonneg hN0.le (max θ 0))).trans hp
    exact_mod_cast hf
  have hK1:1≤K:=by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using (one_le_rpow hN1 (le_max_right θ 0))
  have bound (t:ℝ) (ht:(N:ℝ)≤t) (ht3:t≤3*(N:ℝ)) :
      (∑q∈Icc 1 K,worstErr t q)≤R := by
    have ht2:2≤t:=by linarith
    have hl:log (N:ℝ)≤log t:=log_le_log hN0 ht
    calc
      _ ≤ C*t/log t^(A+4):=hbv' t ht2 K (hcut t ht ht3)
      _ ≤ M*t/log t^(A+4):=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)) (rpow_nonneg (by linarith : 0≤log t) _)
      _ ≤ M*(3*(N:ℝ))/(log (N:ℝ))^(A+4):=div_le_div₀ (mul_nonneg hM.le (by linarith)) (mul_le_mul_of_nonneg_left ht3 hM.le) (rpow_pos_of_pos hL0 _) (rpow_le_rpow hL0.le hl (by linarith))
      _ = R:=by dsimp [R]; ring
  have boundQ (t:ℝ) (ht:(N:ℝ)≤t) (ht3:t≤3*(N:ℝ)) :
      (∑q∈Icc 1 Q,worstErr t q)≤R := by
    apply le_trans ?_ (bound t ht ht3)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQK) (fun _ _ _=>worstAPError_nonneg _ _)
  have oneBound (t:ℝ) (ht:(N:ℝ)≤t) (ht3:t≤3*(N:ℝ)) : worstErr t 1≤R := by
    apply le_trans ?_ (bound t ht ht3)
    exact single_le_sum (fun q _=>worstAPError_nonneg t q) (mem_Icc.mpr ⟨le_rfl,hK1⟩)
  have hc:centerError N≤2*R:=by
    have h1:=oneBound (N:ℝ) le_rfl (by linarith)
    have h2:=oneBound (2*(N:ℝ)) (by linarith) (by linarith)
    unfold centerError
    linarith
  have hpoint:∀a∈range (⌊log (N:ℝ)⌋₊+1),
      (∑q∈Icc 1 Q,(worstErr (2*(N:ℝ)+a) q+worstErr ((N:ℝ)+a) q))≤2*R := by
    intro a ha
    have haL:(a:ℝ)≤log (N:ℝ):=by
      apply le_trans (show (a:ℝ)≤⌊log (N:ℝ)⌋₊ by exact_mod_cast (show a≤⌊log (N:ℝ)⌋₊ by have:=mem_range.mp ha;omega))
      exact Nat.floor_le hL0.le
    have haN:(a:ℝ)≤N:=haL.trans (Real.log_le_self hN0.le)
    have ha0:(0:ℝ)≤a:=Nat.cast_nonneg a
    rw [sum_add_distrib]
    have h1:=boundQ (2*(N:ℝ)+a) (by linarith) (by linarith)
    have h2:=boundQ ((N:ℝ)+a) (by linarith) (by linarith)
    linarith
  have hphi:(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤4*(log (N:ℝ))^2:=by
    apply (phiBound Q).trans
    have hh:=harmBound Q N (hQK.trans hKN) hL
    have hh0:0≤(harmonic Q:ℝ):=by simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]; positivity
    nlinarith
  have hu:=sum_uniform_bound N Q R hR hL hpoint hc hphi
  apply hu.trans
  dsimp [R]
  have he:(log (N:ℝ))^(A+4)=(log (N:ℝ))^A*(log (N:ℝ))^4:=by rw [rpow_add hL0]; norm_num
  rw [he]
  have hpos:0<(log (N:ℝ))^A:=rpow_pos_of_pos hL0 A
  apply (le_div_iff₀ hpos).mpr
  field_simp
  nlinarith [sq_nonneg (log (N:ℝ)-1)]
end GPYAdapter

open Finset Real Filter
open scoped Topology
def GPYTarget : Prop :=
  (Tendsto (fun N : ℕ => (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (N : ℝ))
    atTop (𝓝 1)) ∧
  ∀ θ : ℝ, θ < 1 / 2 → ∀ A : ℝ, 0 < A → ∃ B > (0 : ℝ), ∀ N : ℕ, 2 < N →
    ∃ E : ℕ → ℝ, (∀ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, 0 ≤ E q ∧
      ∀ c a : ℕ, a ≤ ⌊log (N : ℝ)⌋₊ → Nat.Coprime (c + a) q →
        |(∑ n ∈ (Ioc N (2 * N)).filter (fun n => (n + a).Prime ∧ n % q = c % q),
            log ((n + a : ℕ) : ℝ)) -
          (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (q.totient : ℝ)| ≤ E q) ∧
      ∑ q ∈ Icc 1 ⌊(N : ℝ) ^ θ⌋₊, E q ≤ B * (N : ℝ) / (log (N : ℝ)) ^ A


namespace GPYAdapter
open Finset Real Filter
lemma finite_initial_bound (F : ℕ → ℝ) (B C : ℝ) (hC : 0 < C)
    (h : ∀ᶠ x : ℕ in atTop, F x ≤ C*x/(Real.log x)^B) :
    ∃ D > (0:ℝ), ∀ x : ℕ, 2 < x → F x ≤ D*x/(Real.log x)^B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let T := ∑ i ∈ range N, |F i * (Real.log i)^B / i|
  have t0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C+T,by linarith,?_⟩
  intro x hx
  have xp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have L : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1<x))
  have lb := Real.rpow_pos_of_pos L B
  by_cases hnx : N ≤ x
  · exact (hN x hnx).trans (by gcongr; linarith)
  have hk : F x * (Real.log x)^B / x ≤ T := (le_abs_self _).trans
    (single_le_sum (fun (i : ℕ) _ => abs_nonneg (F i * (Real.log i)^B / i))
      (mem_range.mpr (by omega : x < N)))
  apply (le_div_iff₀ lb).mpr
  exact (div_le_iff₀ xp).mp (by linarith : F x * (Real.log x)^B / x ≤ C+T)

end GPYAdapter

open Finset Real Filter GPYAdapter MaynardH2
open scoped Topology

theorem adapter_final (dyadic_pnt_verified : Tendsto (fun N : ℕ => (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (N : ℝ)) atTop (𝓝 1)) (hbv : HasBombieriVinogradov) (phiBound:∀Q:ℕ,(∑q∈Icc 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2) (harmBound:∀Q N:ℕ,Q≤N→1≤log (N:ℝ)→(harmonic Q:ℝ)≤2*log (N:ℝ)) : GPYTarget := by
  classical
  refine ⟨dyadic_pnt_verified, ?_⟩
  intro θ hθ A hA
  obtain ⟨C,hC,he⟩ := eventual_uniform_sum hbv phiBound harmBound θ A hθ hA
  obtain ⟨D,hD,hall⟩ := finite_initial_bound
    (fun N => ∑ q ∈ Icc 1 ⌊(N:ℝ)^θ⌋₊,uniformError N q) A C hC he
  refine ⟨D,hD,?_⟩
  intro N hN
  refine ⟨uniformError N,?_,hall N hN⟩
  intro q hq
  refine ⟨uniform_nonneg N q,?_⟩
  intro c a ha hc
  exact shifted_bound (mem_Icc.mp hq).1 ha hc
