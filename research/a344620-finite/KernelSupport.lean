import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace A344620Finite

-- A fuel-bounded version of Mathlib's quadratic reciprocity evaluator.
-- Returning zero on exhausted fuel cannot certify a residue.
def jac : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | k+1, a, b =>
    if a = 0 then 0
    else if a = 1 then 1
    else if a % 2 = 0 then
      if b % 8 = 3 ∨ b % 8 = 5 then -jac k (a/2) b else jac k (a/2) b
    else if a % 4 = 3 ∧ b % 4 = 3 then -jac k (b%a) a else jac k (b%a) a

theorem jac_correct (k a b : ℕ) (hb : b % 2 = 1) (hb1 : 1 < b)
    (hn : jac k a b ≠ 0) : jac k a b = jacobiSym a b := by
  induction k generalizing a b with
  | zero => simp [jac] at hn
  | succ k ih =>
    unfold jac at hn ⊢
    split_ifs at hn ⊢ with ha0 ha1 ha2 hs hs
    · contradiction
    · simp [ha1]
    · have h := ih (a/2) b hb hb1 (neg_ne_zero.mp hn)
      rw [h]
      have he := jacobiSym.even_odd (a := (a : ℤ)) (b := b) (by exact_mod_cast ha2) hb
      simpa [hs] using he
    · have h := ih (a/2) b hb hb1 hn
      rw [h]
      have he := jacobiSym.even_odd (a := (a : ℤ)) (b := b) (by exact_mod_cast ha2) hb
      simpa [hs] using he
    · have h := ih (b%a) a (by omega) (by omega) (neg_ne_zero.mp hn)
      rw [h]
      have he := jacobiSym.quadratic_reciprocity_if (a := a) (b := b) (by omega) hb
      rw [jacobiSym.mod_left (b : ℤ) a] at he
      simpa [hs] using he
    · have h := ih (b%a) a (by omega) (by omega) hn
      rw [h]
      have he := jacobiSym.quadratic_reciprocity_if (a := a) (b := b) (by omega) hb
      rw [jacobiSym.mod_left (b : ℤ) a] at he
      simpa [hs] using he

abbrev passes (p a : ℕ) : Prop :=
  2 ≤ a ∧ a^2+1 < p ∧ jac 32 (2*a) p = 1 ∧ jac 32 (a^2-1) p = 1 ∧ jac 32 (a^2+1) p = 1
def block (b : ℕ) : Prop :=
  ∀ i : Fin 1000, let p := 2*(1000*b+i.val)+1
    828 < p → p.Prime → ∃ a : Fin 79, passes p a.val

def small : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,151]

def blockCheck (b : ℕ) : Bool := (List.range 1000).all fun i =>
  let p := 2*(1000*b+i)+1
  p ≤ 828 || small.any (fun q => p % q == 0) ||
    (List.range 77).any (fun j => decide (passes p (j+2)))

theorem block_sound (b : ℕ) (hc : blockCheck b = true) : block b := by
  intro i
  dsimp only
  intro hlo hp
  have h := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  rcases h with (h | ⟨q, hq, hdiv⟩) | ⟨j, hj, ha⟩
  · omega
  · have hqbound : 1 < q ∧ q ≤ 151 := by
      simp [small] at hq
      omega
    have hd := (hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hdiv))
    omega
  · exact ⟨⟨j+2, by have := List.mem_range.mp hj; omega⟩, ha⟩


def certCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, p, code =>
    if p ≤ 828 || small.any (fun q => p % q == 0) then certCheck k (p+2) code
    else decide (passes p (code % 79)) && certCheck k (p+2) (code/79)

theorem screen_false (p : ℕ) (hlo : 828 < p) (hp : p.Prime) :
    (p ≤ 828 || small.any (fun q => p % q == 0)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨q,hq,hd⟩
  · omega
  · have hqbound : 1 < q ∧ q ≤ 151 := by simp [small] at hq; omega
    have := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hd)
    omega

theorem cert_sound (k p code : ℕ) (hc : certCheck k p code = true) :
    ∀ i : ℕ, i < k → 828 < p+2*i → (p+2*i).Prime →
      ∃ a : Fin 79, passes (p+2*i) a.val := by
  induction k generalizing p code with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi hlo hp
    cases i with
    | zero =>
      simp only [mul_zero, add_zero] at hlo hp ⊢
      simp only [certCheck, screen_false p hlo hp, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨⟨code%79, Nat.mod_lt _ (by decide)⟩, hc.1⟩
    | succ i =>
      have htail : ∃ c, certCheck k (p+2) c = true := by
        simp only [certCheck] at hc
        split_ifs at hc with h
        · exact ⟨code,hc⟩
        · simp only [Bool.and_eq_true] at hc
          exact ⟨code/79,hc.2⟩
      obtain ⟨c,hc⟩ := htail
      have he : p+2*i.succ = (p+2)+2*i := by omega
      rw [he] at hlo hp ⊢
      exact ih (p+2) c hc i (by omega) hlo hp

theorem cert_block (b code : ℕ) (hc : certCheck 1000 (2000*b+1) code = true) : block b := by
  intro i
  dsimp only
  have he : 2*(1000*b+i.val)+1 = 2000*b+1+2*i.val := by omega
  rw [he]
  exact cert_sound 1000 (2000*b+1) code hc i.val i.isLt

/-- Stronger than the finite hypothesis in the pending A344620 R1 reduction:
all witnesses can be chosen with parameter at most 78. -/
theorem finite_from_blocks (allBlocks : ∀ b : ℕ, b < 500 → block b) (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) :
    ∃ a ∈ Finset.Icc 2 (p-2).sqrt, a ≤ 78 ∧
      jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3 := by
  have ho : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let b := p / 2000
  let i := (p/2) % 1000
  have hb : b < 500 := by dsimp [b]; omega
  have hi : i < 1000 := Nat.mod_lt _ (by decide)
  have he : 2*(1000*b+i)+1=p := by dsimp [b,i]; omega
  have hc := allBlocks b hb ⟨i,hi⟩
  dsimp only at hc
  rw [he] at hc
  obtain ⟨a, ha, hbound, h1, h2, h3⟩ := hc hlo hp
  have hab : a.val ≤ 78 := by have := a.isLt; omega
  refine ⟨a.val, Finset.mem_Icc.mpr ⟨ha, Nat.le_sqrt'.mpr (by omega)⟩, hab, ?_⟩
  rw [← jac_correct 32 (2*a.val) p ho (by omega) (by omega),
      ← jac_correct 32 (a.val^2-1) p ho (by omega) (by omega),
      ← jac_correct 32 (a.val^2+1) p ho (by omega) (by omega), h1, h2, h3]
  norm_num
end A344620Finite
