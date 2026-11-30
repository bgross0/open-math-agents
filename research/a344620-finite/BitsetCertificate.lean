import A344620Tables
import A344620BitsSupport

namespace A344620Bits
open A344620Finite

abbrev Good (p : ℕ) : Prop :=
  ∃ a ∈ Finset.Icc 2 (p-2).sqrt, a ≤ 78 ∧
    jacobiSym (2*a : ℕ) p + jacobiSym (a^2-1 : ℕ) p + jacobiSym (a^2+1 : ℕ) p = 3

structure GoodMask where
  bits : ℕ
  good : ∀ p : ℕ, p.Prime → 828 < p → bits.testBit p = true → Good p

def lowMask : GoodMask := ⟨2^829-1, by
  intro p hp hlo hb
  have h : p < 829 := by simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hb
  omega⟩

def divisorMask (q k : ℕ) (hq : 1 < q) (hsmall : q ≤ 151) : GoodMask :=
  ⟨tile q 1 k, by
    intro p hp hlo hb
    have hpow : 1 < 2^q := Nat.one_lt_pow (by omega) (by decide)
    rw [tile_testBit q 1 k hpow p, Bool.and_eq_true] at hb
    have hr : p % q = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb.2
    have h := hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hr)
    omega⟩

theorem symbol_tile (n bits k : ℕ) (hn : 0 < n) (hbits : bits < 2^(4*n))
    (hc : tableCheck n bits = true) (p : ℕ) (hp : Odd p)
    (hb : (tile (4*n) bits k).testBit p = true) : jacobiSym (n : ℤ) p = 1 := by
  rw [tile_testBit (4*n) bits k hbits p, Bool.and_eq_true] at hb
  exact table_sound n bits hn hc p hp hb.2

def maskOfSymbols (a bits : ℕ) (ha2 : 2 ≤ a) (ha78 : a ≤ 78) (hab : a^2+2 ≤ 829)
    (hs : ∀ p : ℕ, Odd p → bits.testBit p = true →
      jacobiSym (2*a : ℕ) p = 1 ∧ jacobiSym (a^2-1 : ℕ) p = 1 ∧ jacobiSym (a^2+1 : ℕ) p = 1) : GoodMask :=
  ⟨bits, by
    intro p hp hlo hb
    obtain ⟨h1,h2,h3⟩ := hs p (hp.odd_of_ne_two (by omega)) hb
    refine ⟨a, Finset.mem_Icc.mpr ⟨ha2, Nat.le_sqrt'.mpr (by omega)⟩, ha78, ?_⟩
    rw [h1,h2,h3]
    norm_num⟩

/-- Each base-158000 digit records an offset below 2000 and a parameter below 79. -/
def sparseMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, code => 2^((code%158000)/79) ||| sparseMask n (code/158000)

def sparseCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, b, code =>
    decide (passes (2000*b+(code%158000)/79) (code%79)) && sparseCheck n b (code/158000)

theorem sparse_sound (n b code i : ℕ) (hc : sparseCheck n b code = true)
    (hb : (sparseMask n code).testBit i = true) : ∃ a : Fin 79, passes (2000*b+i) a.val := by
  induction n generalizing code with
  | zero => simp [sparseMask] at hb
  | succ n ih =>
    simp only [sparseCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [sparseMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at hb
    rcases hb with he | hb
    · subst i
      exact ⟨⟨code%79, Nat.mod_lt _ (by decide)⟩, hc.1⟩
    · exact ih (code/158000) hc.2 hb

structure Chunk where
  block : ℕ
  count : ℕ
  code : ℕ
  valid : sparseCheck count block code = true

theorem good_of_passes (p : ℕ) (hp : p.Prime) (hlo : 828 < p)
    (hw : ∃ a : Fin 79, passes p a.val) : Good p := by
  obtain ⟨a, ha, hbound, hfast⟩ := hw
  obtain ⟨h1,h2,h3⟩ := fastPass_sound p a.val (hp.odd_of_ne_two (by omega)) (by omega) hfast
  have ha78 : a.val ≤ 78 := by have := a.isLt; omega
  refine ⟨a.val, Finset.mem_Icc.mpr ⟨ha, Nat.le_sqrt'.mpr (by omega)⟩, ha78, ?_⟩
  rw [h1,h2,h3]
  norm_num

def chunkMask (c : Chunk) : GoodMask :=
  ⟨sparseMask c.count c.code <<< (2000*c.block), by
    intro p hp hlo hb
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hb
    have hle : 2000*c.block ≤ p := of_decide_eq_true hb.1
    have hw := sparse_sound c.count c.block c.code (p-2000*c.block) c.valid hb.2
    have he : 2000*c.block+(p-2000*c.block) = p := by omega
    rw [he] at hw
    exact good_of_passes p hp hlo hw⟩

def unionMasks (masks : List GoodMask) : GoodMask :=
  ⟨(masks.map GoodMask.bits).foldr (· ||| ·) 0, by
    intro p hp hlo hb
    obtain ⟨bits,hm,hbit⟩ := (bit_fold_or (masks.map GoodMask.bits) p).mp hb
    obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
    rw [← he] at hbit
    exact m.good p hp hlo hbit⟩

theorem finite_of_coverage (masks : List GoodMask)
    (hc : (unionMasks masks).bits &&& (2^1000001-1) = 2^1000001-1)
    (p : ℕ) (hp : p.Prime) (hlo : 828 < p) (hhi : p ≤ 1000000) : Good p := by
  have h := congrArg (fun n : ℕ => n.testBit p) hc
  have hlt : p < 1000001 := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hlt, decide_true,
    Bool.and_true] at h
  exact (unionMasks masks).good p hp hlo h

end A344620Bits
