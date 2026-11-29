import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

/-!
# Lower bounds for a repeated prime supplying 19

In the sparse repeated-prime branch of PR 43389, at least one repeated prime
must supply 7 or 19. The theorem of cbastean (PR 48057) excludes 7 and
classifies the supplier of 19 by its residue modulo 19. Here the supplier is
at least 8677, at least 12457 in residues 8 and 12, and at least 37657 in
residue 18.

First, no repeated prime is below 2626. Induction on simple primes then
restricts the support below 2626 to 2, 3, 5, 7, 19, 31, 223, 991 and 1783.
For k = 1, 3, 9 the finite certificates screen z^k + 1. A composite candidate
has a proper divisor. For a prime candidate the certificate checks a forbidden
divisor or an extra factor of 19. Lean checks the certificate entries by reduction
in the kernel. The pointwise budget comes from the sibling reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.
-/
namespace OMA.NineteenSupplier

set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R2_H1_R1 hiding H1 H2 H3 main

lemma kernel_pointwise_budget {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * p := by
  let f (w : ℕ) : ℚ := ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hden (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have ha : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hz w hw
    linarith
  have hOne (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    apply (le_div_iff₀ (hden w hw)).2
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hsub : {p} ⊆ S := Finset.singleton_subset_iff.mpr hp
  have hle : f p ≤ ∏ w ∈ S, f w := by
    simpa using Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun w hw ↦ (by norm_num : (0 : ℚ) ≤ 1).trans (hOne w (hsub hw)))
      (fun w hw _ ↦ hOne w hw)
  have h := hle.trans hupper
  change ((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card) ≤ 2101 / 2097 at h
  exact_mod_cast (show 2101 * (S.card : ℚ) + 6299 ≤ 4 * p by
    linarith only [(div_le_iff₀ (hden p hp)).mp h])

def allowed : Finset ℕ := {2,3,5,7,19,31,223,991,1783}

private lemma prime_source_unique {n c u v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : c.Prime) (hc2 : c ≠ 2) (hf : n.factorization c = 1)
    (hu : u ∈ n.primeFactors) (hv : v ∈ n.primeFactors)
    (hcu : c ∣ 1+u^n.factorization u) (hcv : c ∣ 1+v^n.factorization v) : u=v := by
  obtain ⟨t,_,_,h⟩ := unique_factor_of_simple_prime hn hc hc2 hf
  have h1 : u=t := by by_contra hne; exact h _ (mem_erase.mpr ⟨hne,hu⟩) hcu
  have h2 : v=t := by by_contra hne; exact h _ (mem_erase.mpr ⟨hne,hv⟩) hcv
  exact h1.trans h2.symm

private lemma component {n u r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : u ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (h : r ∣ 1+u^n.factorization u) : r ∣ n := by
  have hd := h.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hu)
  rw [prod_eq_two_mul_up hn] at hd
  exact (hr.dvd_mul.mp hd).resolve_left (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))

/-- One arithmetic witness for each successive element of a progression. -/
private def verify (test : ℕ → ℕ → Bool) (step start : ℕ) : List ℕ → Bool
  | [] => true
  | u :: tail => test start u && verify test step (start+step) tail

private theorem verify_sound {test : ℕ → ℕ → Bool} {step start j : ℕ} {data : List ℕ}
    (ok : verify test step start data = true) (hj : j < data.length) :
    ∃ w, test (start+step*j) w = true := by
  induction data generalizing start j with
  | nil => simp at hj
  | cons w tail ih =>
    obtain ⟨hh,ht⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => exact ⟨w,by simpa using hh⟩
    | succ j =>
      have hlt : j < tail.length := by simpa using hj
      simpa only [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih ht hlt

private def proper (p w : ℕ) : Bool := decide (1<w ∧ w<p ∧ w ∣ p)

private lemma proper_false {p : ℕ} (hp : p.Prime) (w : ℕ) : proper p w = false := by
  simp only [proper,decide_eq_false_iff_not]
  rintro ⟨h1,hlt,hd⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h|h <;> omega

private def smallEntry (p w : ℕ) : Bool :=
  decide (p<152) || decide (p ∈ allowed) || decide (3 ∣ 1+p) || decide (5 ∣ 1+p) ||
  decide (7 ∣ 1+p) || decide (19 ∣ 1+p) || proper p w ||
  decide (w.Prime ∧ w ∣ 1+p ∧ w ∉ allowed)

private def smallData : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79, 41, 0, 5, 0, 11,
    97, 0, 5, 53, 7, 0, 0, 5, 11, 13, 11, 0, 0, 17, 139, 71,
    0, 5, 7, 0, 157, 0, 5, 83, 13, 7, 0, 5, 19, 23, 11, 0,
    5, 0, 199, 13, 0, 5, 211, 7, 0, 0, 5, 11, 229, 29, 0, 0,
    13, 61, 0, 0, 5, 7, 0, 131, 0, 5, 271, 137, 7, 0, 5, 11,
    17, 11, 0, 5, 0, 0, 307, 0, 5, 79, 7, 0, 0, 5, 331, 23,
    337, 0, 0, 173, 17, 19, 0, 5, 0, 0, 367, 0, 5, 47, 379, 7,
    0, 5, 11, 197, 13, 0, 5, 0, 19, 103, 0, 0, 29, 7, 0, 0,
    5, 13, 439, 13, 0, 0, 17, 227, 11, 0, 5, 7, 0, 23, 0, 5,
    31, 11, 7, 0, 5, 0, 499, 17, 0, 5, 0, 13, 11, 0, 5, 263,
    7, 0, 0, 5, 23, 17, 547, 0, 0, 11, 13, 281, 0, 5, 7, 0,
    577, 0, 5, 293, 0, 7, 0, 5, 601, 17, 607, 0, 5, 0, 619, 11,
    0, 5, 13, 7, 0, 0, 5, 0, 11, 163, 0, 0, 661, 83, 31, 0,
    5, 7, 0, 29, 0, 5, 691, 19, 7, 0, 0, 17, 13, 89, 0, 5,
    0, 181, 727, 0, 5, 23, 7, 0, 0, 5, 19, 11, 17, 0, 0, 383,
    29, 193, 0, 5, 7, 0, 11, 0, 5, 37, 17, 7, 0, 5, 811, 11,
    0, 0, 5, 0, 829, 13, 0, 5, 41, 7, 0, 0, 5, 29, 17, 431,
    0, 0, 13, 0, 877, 0, 5, 7, 0, 0, 0, 5, 17, 13, 7, 0,
    5, 229, 11, 19, 0, 5, 0, 467, 937, 0, 5, 31, 7, 0, 0, 5,
    17, 41, 967, 0, 0, 61, 19, 13, 0, 0, 7, 0, 997, 0, 5, 503,
    1009, 7, 0, 5, 13, 23, 13, 0, 5, 0, 31, 521, 0, 5, 11, 7,
    0, 0, 5, 13, 1069, 67, 0, 0, 23, 11, 41, 0, 5, 7, 0, 0,
    0, 5, 11, 17, 7, 0, 5, 563, 37, 31, 0, 5, 0, 11, 37, 0,
    5, 17, 0, 0, 0, 5, 1171, 587, 13, 0, 0, 593, 29, 149, 0, 5,
    7, 0, 19, 0, 5, 0, 23, 7, 0, 5, 23, 617, 1237, 0, 5, 0,
    11, 313, 0, 5, 13, 7, 0, 0, 0, 11, 1279, 11, 0, 0, 29, 13,
    1297, 0, 5, 7, 0, 43]

private lemma small_ok : verify smallEntry 6 1 smallData = true := by decide +kernel

private theorem small_table {p : ℕ} (hpb : p<2626)
    (hl : 152≤p) (hp : p.Prime) (hr : p%3=1) (hout : p ∉ allowed)
    (h3 : ¬3 ∣ 1+p) (h5 : ¬5 ∣ 1+p) (h7 : ¬7 ∣ 1+p) (h19 : ¬19 ∣ 1+p) :
    ∃ r, r.Prime ∧ r ∣ 1+p ∧ r ∉ allowed := by
  obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
  have hrep : 1+6*(p/6) = p := by omega
  have hj : p/6 < smallData.length := by change p/6 < 438; omega
  obtain ⟨w,hw⟩ := verify_sound small_ok hj
  rw [hrep] at hw
  exact ⟨w,by simpa [smallEntry,Nat.not_lt.mpr hl,hout,h3,h5,h7,h19,proper_false hp] using hw⟩

theorem small_support {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ p ∈ S, 2626 ≤ p) (hz : z ∈ S) (hs : 19 ∣ 1+z^n.factorization z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hlow : ∀ p : ℕ, p.Prime → p ∣ n → p < 152 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (hrest : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p%3=1) :
    ∀ p : ℕ, p < 2626 → p.Prime → p ∣ n → p ∈ allowed := by
  have mem {q : ℕ} (hq : q.Prime) (hd : q ∣ n) : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩
  have hnot {p : ℕ} (hl : p < 2626) : p ∉ S := fun h => (not_le_of_gt hl) (hbig _ h)
  have simple {p : ℕ} (hl : p < 2626) (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) :=
    factorization_eq_one_of_notMem hn.2 hS hp h2 hd (hnot hl)
  have hzm := mem ((hS z).mp hz).1 ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS z).mp hz).2.2)
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hpb hp hpn
    by_contra hnmem
    have ne {q : ℕ} (hq : q ∈ allowed) : p ≠ q := by rintro rfl; exact hnmem hq
    have h2 := ne (q := 2) (by decide)
    have hm := mem hp hpn
    have hfac := simple hpb hp h2 hpn
    have hr := hrest p hm h2 (ne (by decide : 3 ∈ allowed)) (ne (by decide : 5 ∈ allowed)) (hnot hpb)
    have h152 : 152 ≤ p := by
      by_contra! hl
      rcases hlow p hp hpn hl with hh|hh|hh|hh|hh|hh <;> subst p <;> exact hnmem (by decide)
    have used {c u : ℕ} (hcp : c.Prime) (hc2 : c ≠ 2) (hcf : n.factorization c=1)
        (hu : u ∈ n.primeFactors) (hcu : c ∣ 1+u^n.factorization u) (hpu : p ≠ u) :
        ¬c ∣ 1+p := fun h => hpu (prime_source_unique hn hcp hc2 hcf hm hu (by simpa [hfac] using h) hcu)
    have block3 := used (by decide : Nat.Prime 3) (by decide) (simple (by decide) (by decide) (by decide) h3)
      (mem (by decide) h5) (by rw [simple (by decide) (by decide) (by decide) h5]; decide) (ne (by decide : 5 ∈ allowed))
    have block5 := used (by decide : Nat.Prime 5) (by decide) (simple (by decide) (by decide) (by decide) h5)
      (mem (by decide) h19) (by rw [simple (by decide) (by decide) (by decide) h19]; decide) (ne (by decide : 19 ∈ allowed))
    have block7 := used (by decide : Nat.Prime 7) (by decide) (simple (by decide) (by decide) (by decide) h7)
      (mem (by decide) h223) (by rw [simple (by decide) (by decide) (by decide) h223]; decide) (ne (by decide : 223 ∈ allowed))
    have block19 := used (by decide : Nat.Prime 19) (by decide) (simple (by decide) (by decide) (by decide) h19)
      hzm hs (by have := hbig _ hz; omega)
    obtain ⟨r,hrp,hrd,hout'⟩ := small_table hpb h152 hp hr hnmem block3 block5 block7 block19
    have h2r : r ≠ 2 := by rintro rfl; exact hout' (by decide)
    have hrn := component hn hm hrp h2r (by simpa [hfac] using hrd)
    have hlt : r < p := by
      have hle := Nat.le_of_dvd (by omega : 0 < 1+p) hrd
      have he := hp.odd_of_ne_two h2
      have he' := hrp.odd_of_ne_two h2r
      have hne : r ≠ p := by
        intro hh
        have h' : r ∣ 1+r := by simpa [hh] using hrd
        have h1 := (Nat.dvd_add_iff_left (dvd_refl r)).mpr h'
        exact hrp.not_dvd_one h1
      obtain ⟨a,ha⟩ := he
      obtain ⟨b,hb⟩ := he'
      omega
    exact hout' (ih r hlt (by omega) hrp hrn)

def blockers : List ℕ := [7, 5, 13, 11, 37, 79, 151, 23, 109, 173, 193, 47, 61, 211, 241, 43, 53, 181, 199, 283, 379, 409, 17, 29, 59, 73, 89, 101, 113, 127, 139, 229, 233, 257, 269, 313, 317, 331, 347, 359, 373, 419, 433, 449, 467, 523, 541, 613, 631, 661, 719, 739, 743, 751, 769, 811, 853, 937, 2029, 2141]

private theorem blocker_spec : ∀ q ∈ blockers, q.Prime ∧ q ≠ 2 ∧
    (q = 5 ∨ q = 7 ∨ (q < 2626 ∧ q ∉ allowed)) := by decide

private def wheelEntry (k H z d : ℕ) : Bool :=
  decide (z<2626) || decide (H≤z) || proper z d || decide (361 ∣ 1+z^k) ||
  decide (d ∈ blockers ∧ d ∣ 1+z^k)

private lemma wheel_result {k H c j : ℕ} {data : List ℕ}
    (ok : verify (wheelEntry k H) 114 c data = true) (hj : j < data.length) :
    let z := c+114*j
    2626 ≤ z → z < H → z.Prime → ¬361 ∣ 1+z^k →
    (blockers.any fun q => decide (q ∣ 1+z^k)) = true := by
  dsimp only
  intro hl hu hp hs
  obtain ⟨w,hw⟩ := verify_sound ok hj
  have h : w ∈ blockers ∧ w ∣ 1+(c+114*j)^k := by
    simpa [wheelEntry,Nat.not_lt.mpr hl,Nat.not_le.mpr hu,proper_false hp,hs] using hw
  exact List.any_eq_true.mpr ⟨w,h.1,decide_eq_true h.2⟩

private def w1_37 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 7, 47, 0, 79, 5, 5, 11, 7, 47,
    5, 29, 7, 53, 41, 5, 17, 59, 11, 7, 5, 11, 0, 17, 139, 5,
    7, 37, 151, 7, 5, 5, 11, 7, 13, 5, 61, 89, 13, 23, 5, 0,
    193, 11, 199, 5, 5, 7, 211, 47, 5, 13, 37, 31, 7, 5, 5, 7,
    241, 73, 0, 7, 11, 71, 13, 5, 5, 17, 7, 29, 5, 7, 283, 13,
    79, 5, 11, 13, 7, 0, 5, 5, 7, 79, 17, 5, 53, 11, 331, 7,
    5, 5, 7, 173, 89, 5, 7, 61, 0, 7, 5, 17, 373, 7, 379, 5,
    7, 23, 83, 11, 5, 5, 13, 7, 409, 5, 13, 0, 17, 53, 5, 5,
    433, 109, 7, 5, 37, 29, 11, 13, 5, 7, 73, 233, 71, 5, 0, 41,
    7, 53, 5, 43, 11, 47, 67, 5, 31, 97, 7, 257, 5, 5, 7, 11,
    23, 0, 29, 269, 61, 7, 5, 5, 7, 37, 11, 5, 7, 113, 13, 17,
    5, 5, 11, 7, 0, 5, 23, 31, 41, 59, 5, 13, 613, 89, 43, 5,
    11, 7, 631, 317, 5, 83, 53, 0, 7, 5, 5, 11, 661, 23, 5, 7,
    107, 17, 7, 5, 5, 13, 7, 347, 5, 67, 0, 139, 29, 5, 101, 359,
    7, 11, 5, 5, 7, 23, 739, 5, 5, 43, 751, 7, 5, 0, 79, 13,
    769, 5, 7, 17, 59, 31, 5, 11, 13, 7, 97, 5, 13, 101, 811, 11,
    0, 5, 11, 7, 17, 5, 5, 7, 29, 13, 5, 5, 853, 11, 7, 5,
    5, 7, 23, 0, 5, 7, 13, 131, 11, 5, 71, 449, 7, 113, 5, 151,
    11, 229, 47, 5, 5, 179, 0, 467, 5, 23, 7, 103, 13, 5, 11, 59,
    13, 7, 5, 29, 7, 61, 11, 5, 7, 0, 0]

private lemma w1_37_ok : verify (wheelEntry 1 37657) 114 37 w1_37 = true := by decide +kernel

private theorem check1 : ∀ c : Fin 114, c.val%6=1 → 19 ∣ 1+c.val^1 →
    ∀ j : Fin 331, let z := c.val+114*j.val
    2626 ≤ z → z < 37657 → z.Prime → ¬361 ∣ 1+z^1 →
    (blockers.any fun q => decide (q ∣ 1+z^1)) = true := by
  have table : ∀ c : Fin 114, c.val%6=1 → 19 ∣ 1+c.val^1 → c.val=37 := by decide +kernel
  intro c hc hd j
  have he := table c hc hd
  rw [he]; exact wheel_result w1_37_ok j.isLt

private def w3_31 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 7, 173, 43, 5, 5, 11, 47, 7, 5,
    0, 7, 43, 7, 5, 7, 937, 11, 7, 5, 61, 7, 7, 13, 5, 17,
    13, 41, 11, 0, 59, 151, 23, 37, 5, 7, 7, 29, 73, 5, 31, 7,
    17, 7, 5, 5, 43, 53, 0, 5, 7, 313, 13, 7, 5, 23, 7, 7,
    13, 5, 83, 11, 13, 7, 5, 5, 29, 0, 41, 5, 67, 7, 11, 241,
    5, 13, 17, 7, 7, 5, 89, 61, 743, 11, 5, 7, 0, 0]

private lemma w3_31_ok : verify (wheelEntry 3 12457) 114 31 w3_31 = true := by decide +kernel

private def w3_37 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 7, 47, 0, 7, 5, 5, 11, 7, 47,
    5, 29, 7, 13, 41, 5, 17, 7, 7, 7, 5, 11, 0, 151, 7, 5,
    7, 37, 13, 7, 5, 7, 11, 7, 13, 5, 61, 151, 13, 7, 5, 0,
    193, 11, 79, 5, 7, 7, 211, 47, 5, 13, 37, 31, 7, 5, 5, 7,
    241, 73, 0, 7, 11, 71, 13, 5, 7, 17, 7, 29, 5, 7, 283, 7,
    79, 5, 11, 13, 7, 0, 5, 7, 7, 79, 17, 5, 53, 0]

private lemma w3_37_ok : verify (wheelEntry 3 12457) 114 37 w3_37 = true := by decide +kernel

private def w3_103 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 5, 17, 7, 13, 0, 5, 7, 13, 13,
    11, 5, 23, 7, 7, 29, 5, 7, 11, 17, 67, 5, 5, 61, 0, 43,
    5, 7, 7, 61, 37, 5, 11, 7, 13, 7, 5, 5, 53, 37, 71, 5,
    7, 0, 29, 7, 5, 13, 59, 7, 13, 5, 7, 17, 11, 83, 5, 5,
    23, 7, 13, 5, 0, 7, 181, 11, 5, 37, 43, 7, 7, 5, 31, 13,
    13, 7, 5, 7, 719, 37, 7, 0, 7, 7, 7, 79, 5, 0]

private lemma w3_103_ok : verify (wheelEntry 3 12457) 114 103 w3_103 = true := by decide +kernel

private theorem check3 : ∀ c : Fin 114, c.val%6=1 → 19 ∣ 1+c.val^3 →
    ∀ j : Fin 110, let z := c.val+114*j.val
    2626 ≤ z → z < 12457 → z.Prime → ¬361 ∣ 1+z^3 →
    (blockers.any fun q => decide (q ∣ 1+z^3)) = true := by
  have table : ∀ c : Fin 114, c.val%6=1 → 19 ∣ 1+c.val^3 → c.val=31 ∨ c.val=37 ∨ c.val=103 := by decide +kernel
  intro c hc hd j
  rcases table c hc hd with he|he|he
  · rw [he]; exact wheel_result w3_31_ok j.isLt
  · rw [he]; exact wheel_result w3_37_ok j.isLt
  · rw [he]; exact wheel_result w3_103_ok j.isLt

private def w9_13 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 5, 7, 7, 13, 11, 5, 5, 7, 7,
    7, 5, 5, 7, 23, 7, 5, 0, 17, 43, 7, 5, 47, 37, 7, 41,
    5, 11, 29, 7, 13, 5, 31, 61, 7, 17, 0, 23, 7, 13, 73, 5,
    5, 13, 7, 7, 5, 5, 7, 11, 7, 5, 7, 2141, 0]

private lemma w9_13_ok : verify (wheelEntry 9 8677) 114 13 w9_13 = true := by decide +kernel

private def w9_31 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 7, 173, 43, 5, 5, 11, 47, 7, 5,
    0, 7, 43, 7, 5, 7, 379, 11, 7, 5, 61, 7, 7, 13, 5, 17,
    13, 41, 11, 0, 59, 151, 23, 37, 5, 7, 7, 29, 109, 5, 31, 7,
    17, 7, 5, 5, 43, 53, 0, 5, 7, 37, 13, 7, 0]

private lemma w9_31_ok : verify (wheelEntry 9 8677) 114 31 w9_31 = true := by decide +kernel

private def w9_37 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 7, 47, 0, 7, 5, 5, 11, 7, 47,
    5, 29, 7, 13, 41, 5, 17, 7, 7, 7, 5, 11, 0, 151, 7, 5,
    7, 37, 13, 7, 5, 7, 11, 7, 13, 5, 61, 151, 13, 7, 5, 0,
    193, 11, 79, 5, 7, 7, 37, 47, 5, 13, 37, 31, 0]

private lemma w9_37_ok : verify (wheelEntry 9 8677) 114 37 w9_37 = true := by decide +kernel

private def w9_67 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 5, 7, 7, 7, 5, 5, 7, 11, 13,
    5, 7, 0, 2029, 43, 5, 53, 7, 7, 11, 5, 7, 13, 7, 47, 5,
    29, 11, 73, 173, 5, 0, 7, 523, 181, 5, 5, 7, 7, 7, 5, 11,
    37, 37, 7, 5, 7, 127, 13, 7, 0, 7, 11, 7, 0]

private lemma w9_67_ok : verify (wheelEntry 9 8677) 114 67 w9_67 = true := by decide +kernel

private def w9_79 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 37, 5, 29, 17, 7, 409, 5, 7, 13,
    7, 23, 5, 13, 47, 7, 11, 5, 0, 7, 31, 17, 5, 5, 7, 7,
    7, 5, 5, 71, 199, 7, 5, 7, 23, 13, 7, 0, 11, 13, 7, 53,
    5, 7, 109, 7, 41, 5, 5, 11, 7, 31, 5, 7, 0]

private lemma w9_79_ok : verify (wheelEntry 9 8677) 114 79 w9_79 = true := by decide +kernel

private def w9_91 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 23, 11, 17, 5, 7, 7, 43, 0, 5,
    5, 7, 7, 7, 5, 31, 7, 13, 7, 5, 7, 11, 109, 23, 5, 7,
    7, 0, 79, 5, 13, 13, 7, 7, 5, 11, 419, 17, 29, 5, 7, 7,
    83, 13, 5, 59, 0, 73, 7, 5, 43, 47, 13, 7, 0]

private lemma w9_91_ok : verify (wheelEntry 9 8677) 114 91 w9_91 = true := by decide +kernel

private def w9_97 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 37, 5, 11, 41, 7, 7,
    5, 17, 29, 0, 11, 5, 43, 7, 211, 13, 5, 5, 7, 7, 7, 5,
    5, 7, 11, 23, 5, 7, 0, 13, 7, 5, 7, 7, 7, 11, 5, 29,
    37, 7, 7, 5, 47, 11, 41, 193, 5, 0, 7, 23, 0]

private lemma w9_97_ok : verify (wheelEntry 9 8677) 114 97 w9_97 = true := by decide +kernel

private def w9_103 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 5, 17, 7, 13, 0, 5, 7, 13, 13,
    11, 5, 23, 7, 7, 29, 5, 7, 11, 17, 67, 5, 5, 61, 0, 43,
    5, 7, 7, 61, 37, 5, 11, 7, 13, 7, 5, 5, 53, 37, 71, 5,
    7, 0, 29, 7, 5, 13, 59, 7, 13, 5, 7, 17, 0]

private lemma w9_103_ok : verify (wheelEntry 9 8677) 114 103 w9_103 = true := by decide +kernel

private def w9_109 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 37, 5, 11, 7, 0, 13, 5, 5, 7,
    13, 7, 5, 5, 11, 541, 7, 5, 7, 13, 59, 7, 5, 13, 0, 7,
    13, 5, 37, 37, 7, 7, 5, 5, 43, 7, 11, 5, 7, 7, 37, 23,
    5, 0, 17, 61, 7, 5, 5, 13, 13, 7, 5, 7, 0]

private lemma w9_109_ok : verify (wheelEntry 9 8677) 114 109 w9_109 = true := by decide +kernel

private theorem check9 : ∀ c : Fin 114, c.val%6=1 → 19 ∣ 1+c.val^9 →
    ∀ j : Fin 77, let z := c.val+114*j.val
    2626 ≤ z → z < 8677 → z.Prime → ¬361 ∣ 1+z^9 →
    (blockers.any fun q => decide (q ∣ 1+z^9)) = true := by
  have table : ∀ c : Fin 114, c.val%6=1 → 19 ∣ 1+c.val^9 → c.val=13 ∨ c.val=31 ∨ c.val=37 ∨ c.val=67 ∨ c.val=79 ∨ c.val=91 ∨ c.val=97 ∨ c.val=103 ∨ c.val=109 := by decide +kernel
  intro c hc hd j
  rcases table c hc hd with he|he|he|he|he|he|he|he|he
  · rw [he]; exact wheel_result w9_13_ok j.isLt
  · rw [he]; exact wheel_result w9_31_ok j.isLt
  · rw [he]; exact wheel_result w9_37_ok j.isLt
  · rw [he]; exact wheel_result w9_67_ok j.isLt
  · rw [he]; exact wheel_result w9_79_ok j.isLt
  · rw [he]; exact wheel_result w9_91_ok j.isLt
  · rw [he]; exact wheel_result w9_97_ok j.isLt
  · rw [he]; exact wheel_result w9_103_ok j.isLt
  · rw [he]; exact wheel_result w9_109_ok j.isLt

/-- Each odd exponent multiplier preserves every divisor of the lower sum. -/
private lemma lift_factor {z k e : ℕ} (ho : Odd e) (hd : k ∣ e) : 1+z^k ∣ 1+z^e := by
  obtain ⟨m,rfl⟩ := hd
  rw [pow_mul,add_comm 1,add_comm 1]
  simpa using (Odd.nat_add_dvd_pow_add_pow (x := z^k) (y := 1) (Nat.odd_mul.mp ho).2)

private lemma certificate_bound {z k H : ℕ} (hp : z.Prime) (hl : 2626 ≤ z) (h6 : z%6=1)
    (h19 : 19 ∣ 1+z^k) (hsq : ¬361 ∣ 1+z^k)
    (hn : ∀ q ∈ blockers, ¬ q ∣ 1+z^k)
    (hcert : ∀ c : Fin 114, c.val%6=1 → 19 ∣ 1+c.val^k →
      ∀ j : Fin (H/114+1), let u := c.val + 114*j.val
      2626 ≤ u → u < H → u.Prime → ¬361 ∣ 1+u^k →
      (blockers.any fun q => decide (q ∣ 1+u^k)) = true) : H ≤ z := by
  by_contra! hlt
  let c : Fin 114 := ⟨z%114,by omega⟩
  let j : Fin (H/114+1) := ⟨z/114,by omega⟩
  have hz : c.val+114*j.val = z := Nat.mod_add_div z 114
  have hmod := ((Nat.mod_modEq z 114).of_dvd (by decide : 19 ∣ 114)).pow k
  have hd := Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl 1).add hmod).trans (Nat.modEq_zero_iff_dvd.mpr h19))
  have hh := hcert c (by dsimp [c]; omega) hd j
  dsimp only at hh
  rw [hz] at hh
  obtain ⟨q,hq,hq'⟩ := List.any_eq_true.mp (hh hl hlt hp hsq)
  exact hn _ hq (of_decide_eq_true hq')

/-- The three lower bounds on the repeated supplier in the normalized 19 branch. -/
theorem supplier_bounds {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hl : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hw : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (ha : 16 ≤ padicValNat 2 n) (h16 : 16 ∣ padicValNat 2 n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (hrest : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p%3=1)
    (hsource : (∃ z ∈ S, 7 ∣ 1+z^n.factorization z) ∨ (∃ z ∈ S, 19 ∣ 1+z^n.factorization z)) :
    ∃ z ∈ S, 19 ∣ 1+z^n.factorization z ∧ 8677 ≤ z ∧
      (z%19=18 → 37657 ≤ z) ∧ ((z%19=8 ∨ z%19=12) → 12457 ≤ z) := by
  obtain ⟨_,h223,_,_,no7,z,hz,hs,hns⟩ := forced_nineteen_source hn hS hl hw ha h16 h5 h7 h19 hsource
  have h4 : 4 ∣ padicValNat 2 n := (by decide : 4 ∣ 16).trans h16
  obtain ⟨_,hlow,_⟩ := (RepeatedSourceCore.core_with_19 hn hS hl hw h4 h5 h7 h19).resolve_left (by omega)
  obtain ⟨ho,_,hcase⟩ := UnitaryNineteen.supplier_valuation_one hs hns
  obtain ⟨⟨r,hr,_,hr3⟩,even⟩ := kernel_seed hn hS hl hw ha
  have hp := ((hS z).mp hz).1
  have hn0 : z%3 ≠ 0 := by
    intro h; have he := hp.dvd_iff_eq (by decide : 3 ≠ 1) |>.mp (Nat.dvd_of_mod_eq_zero h)
    have := (hl z hz).1; omega
  have hn2 : z%3 ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr ho) (even z hz h)
  have hz3 : z%3=1 := by omega
  have hdiff : r ≠ z := by omega
  have hcard : 2 ≤ S.card := by
    have hsub : ({r,z} : Finset ℕ) ⊆ S := by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
    simpa [hdiff] using Finset.card_le_card hsub
  have hbig {u : ℕ} (hu : u ∈ S) : 2626 ≤ u := by
    have := kernel_pointwise_budget hu (fun x hx => (hl x hx).2) hw
    omega
  have hzp := Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS z).mp hz).2.2,hn.2.ne'⟩
  have h6 : z%6=1 := by obtain ⟨v,hv⟩ := hp.odd_of_ne_two ((hS z).mp hz).2.1; omega
  have hlow' := small_support hn hS (fun _ => hbig) hz hs h3 h5 h7 h19 h223 hlow hrest
  have simple {p : ℕ} (hpr : p.Prime) (h2 : p ≠ 2) (hp' : p < 2626) (hd : p ∣ n) :=
    factorization_eq_one_of_notMem hn.2 hS hpr h2 hd (fun hm => (not_le_of_gt hp') (hbig hm))
  have n5 : ¬5 ∣ 1+z^n.factorization z := by
    intro h
    have h19m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hn.2.ne'⟩
    have he := prime_source_unique hn (by decide : Nat.Prime 5) (by decide)
      (simple (by decide) (by decide) (by decide) h5) hzp h19m h
      (by rw [simple (by decide) (by decide) (by decide) h19]; decide)
    have := hbig hz
    omega
  have apply_table {k H : ℕ} (hk : k ∣ n.factorization z) (hd : 19 ∣ 1+z^k)
      (cert : ∀ c : Fin 114, c.val%6=1 → 19 ∣ 1+c.val^k →
        ∀ j : Fin (H/114+1), let u := c.val+114*j.val
        2626 ≤ u → u < H → u.Prime → ¬361 ∣ 1+u^k →
        (blockers.any fun q => decide (q ∣ 1+u^k)) = true) : H ≤ z := by
    have hf := lift_factor (z := z) ho hk
    refine certificate_bound hp (hbig hz) h6 hd (fun h => hns (h.trans hf)) ?_ cert
    intro q hq hqd
    obtain ⟨hqp,hq2,hq'⟩ := blocker_spec q hq
    have hfull := hqd.trans hf
    rcases hq' with rfl|rfl|⟨hsm,hout⟩
    · exact n5 hfull
    · exact no7 z hz hfull
    · exact hout (hlow' q hsm hqp (component hn hzp hqp hq2 hfull))
  have reduced (k : ℕ) (h : 19 ∣ 1+(z%19)^k) : 19 ∣ 1+z^k :=
    Nat.modEq_zero_iff_dvd.mp (((Nat.ModEq.refl 1).add ((Nat.mod_modEq z 19).pow k)).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have linear (hh : z%19=18) : 37657 ≤ z :=
    apply_table (one_dvd _) (reduced 1 (by rw [hh]; decide)) check1
  have cubic (hh : z%19=8 ∨ z%19=12) : 12457 ≤ z := by
    have h18 : z%19 ≠ 18 := by omega
    have hk : 3 ∣ n.factorization z := (hcase h18).elim (fun h => h.2) (fun h => (by decide : 3 ∣ 9).trans h)
    exact apply_table hk (reduced 3 (by rcases hh with h|h <;> rw [h] <;> decide)) check3
  refine ⟨z,hz,hs,?_,linear,cubic⟩
  by_cases h18 : z%19=18
  · have := linear h18; omega
  by_cases hm : z%19=8 ∨ z%19=12
  · have := cubic hm; omega
  have hk := (hcase h18).resolve_left fun h => hm h.1
  have hz19 : ¬19 ∣ z := by
    intro h
    have hpow := dvd_pow h (show n.factorization z ≠ 0 from fun h => by rw [h] at hs; norm_num at hs)
    omega
  have ht : ∀ c : Fin 19, c.val ≠ 0 → (19 ∣ 1+c.val^9 ∨ 19 ∣ c.val^9-1) := by decide
  have h19pos : z%19 ≠ 0 := fun h => hz19 (Nat.dvd_of_mod_eq_zero h)
  rcases ht ⟨z%19,Nat.mod_lt _ (by decide)⟩ h19pos with h|h
  · exact apply_table hk (reduced 9 h) check9
  · exfalso
    change 19 ∣ (z%19)^9-1 at h
    have hpos : 0 < (z%19)^9 := pow_pos (by omega) _
    have hu : (z%19)^9 ≡ 1 [MOD 19] := ((Nat.modEq_iff_dvd' hpos).mpr h).symm
    obtain ⟨m,hM⟩ := hk
    have hmod := ((Nat.mod_modEq z 19).pow 9).symm.trans hu
    have hmod' := hmod.pow m
    rw [← pow_mul,← hM,one_pow] at hmod'
    have hb := ((Nat.ModEq.refl 1).add hmod').symm.trans (Nat.modEq_zero_iff_dvd.mpr hs)
    exact (by decide : ¬19 ∣ 1+1) (Nat.modEq_zero_iff_dvd.mp hb)

end OMA.NineteenSupplier
