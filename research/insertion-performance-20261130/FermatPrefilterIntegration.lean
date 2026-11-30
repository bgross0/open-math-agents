import Mathlib

/-! Verification fixture: the original TernaryCheck and FastSharp definitions and
correctness lemmas are copied from @i-kacba commit a1a7080a8b, via the archived
q31 candidate. FermatPrefilter and its exact integration are by @bgross0. -/

namespace TernaryCheck
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f+1, b, e, m =>
    cond (Nat.beq e 0) (1 % m) (powModAux f b (e / 256) m ^ 256 * b ^ (e % 256) % m)

def powMod (b e m : Nat) : Nat := powModAux (e + 1) b e m

/-- The six primes that the reduction removes from `T`. -/
def excl : List Nat := [7, 17, 67, 83, 331, 661]

/-- Fermat test to base `b`, vacuous at `r = b`. Every prime `r` passes it when `b` is prime. -/
def fermat (b r : Nat) : Bool := Nat.beq r b || Nat.beq (powMod b (r - 1) r) 1

/-- A superset of the admissible primes: above 3, not excluded, Fermat to bases 2, 3, 5, 7. -/
def keep (r : Nat) : Bool :=
  Nat.blt 3 r && (Nat.blt 661 r || !excl.contains r) &&
    fermat 2 r && fermat 3 r && fermat 5 r && fermat 7 r


theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (ble_iff.mp hc) h
theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (blt_iff.mp hc) h
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

/- ## Modular exponentiation and the prime filter -/

theorem powModAux_eq {b m : ℕ} : ∀ f e, e < f → powModAux f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    rw [powModAux]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [beq_false (by omega), cond_false, ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powMod_eq {b e m : ℕ} : powMod b e m = b ^ e % m :=
  powModAux_eq (e + 1) e (by omega)


end TernaryCheck

namespace FermatPrefilter


/-- A nontrivial divisor of both base and modulus prevents a positive power from being one. -/
theorem pow_mod_ne_one_of_dvd {b r e : ℕ} (hb : 1 < b) (he : e ≠ 0)
    (hd : b ∣ r) : b ^ e % r ≠ 1 := by
  intro h
  have hm := Nat.mod_mod_of_dvd (b ^ e) hd
  rw [h, Nat.mod_eq_of_lt hb, Nat.mod_eq_zero_of_dvd (dvd_pow_self b he)] at hm
  omega

def small (r : Nat) : Bool :=
  (r % 3 != 0) && ((r == 5) || (r % 5 != 0)) && ((r == 7) || (r % 7 != 0))

theorem small_true_of_fermat {r : ℕ} (hr : 3 < r)
    (h3 : r = 3 ∨ 3 ^ (r - 1) % r = 1)
    (h5 : r = 5 ∨ 5 ^ (r - 1) % r = 1)
    (h7 : r = 7 ∨ 7 ^ (r - 1) % r = 1) : small r = true := by
  have he : r - 1 ≠ 0 := by omega
  have h3' : r % 3 ≠ 0 := by
    intro h
    have hd := Nat.dvd_of_mod_eq_zero h
    rcases h3 with h3 | h3
    · omega
    · exact pow_mod_ne_one_of_dvd (by decide) he hd h3
  have h5' : r = 5 ∨ r % 5 ≠ 0 := by
    rcases h5 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr fun h => pow_mod_ne_one_of_dvd (by decide) he (Nat.dvd_of_mod_eq_zero h) h5
  have h7' : r = 7 ∨ r % 7 ≠ 0 := by
    rcases h7 with h7 | h7
    · exact Or.inl h7
    · exact Or.inr fun h => pow_mod_ne_one_of_dvd (by decide) he (Nat.dvd_of_mod_eq_zero h) h7
  simp only [small, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨⟨h3', h5'⟩, h7'⟩


end FermatPrefilter

namespace FastSharp
open TernaryCheck (ble_iff blt_iff ble_false blt_false)
abbrev sel {α : Sort _} (c : Bool) (t e : α) : α := Bool.rec (motive := fun _ => α) e t c

/- ## `TernaryCheck.keep` -/

/-- `TernaryCheck.powModAux` with the fuel as a `Nat.rec`. -/
def powModAuxF (b m f : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    (fun _ ih e => sel (Nat.beq e 0) (Nat.mod 1 m)
      (Nat.mod (Nat.mul (Nat.pow (ih (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) m))
    f

def powModF (b e m : Nat) : Nat := powModAuxF b m (Nat.succ e) e

def fermatF (b r : Nat) : Bool := sel (Nat.beq r b) true (Nat.beq (powModF b (Nat.sub r 1) r) 1)

def notExcl (r : Nat) : Bool :=
  sel (Nat.beq r 7) false (sel (Nat.beq r 17) false (sel (Nat.beq r 67) false
    (sel (Nat.beq r 83) false (sel (Nat.beq r 331) false (sel (Nat.beq r 661) false true)))))

def keepFOriginal (r : Nat) : Bool :=
  sel (Nat.blt 3 r)
    (sel (sel (Nat.blt 661 r) true (notExcl r))
      (sel (fermatF 2 r) (sel (fermatF 3 r) (sel (fermatF 5 r) (fermatF 7 r) false) false) false)
      false)
    false


def keepF (r : Nat) : Bool := sel (FermatPrefilter.small r) (keepFOriginal r) false

theorem sel_eq {α : Sort _} (c : Bool) (t e : α) :
    Bool.rec (motive := fun _ => α) e t c = cond c t e := by cases c <;> rfl

theorem sel_cond {α : Sort _} (c : Bool) (t e : α) : sel c t e = cond c t e := by cases c <;> rfl

theorem div_eq' (a b : ℕ) : Nat.div a b = a / b := rfl
theorem mod_eq' (a b : ℕ) : Nat.mod a b = a % b := rfl

/- ## `keep` -/

theorem powModAuxF_eq (b m : ℕ) : ∀ f e, e < f → powModAuxF b m f e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; omega
  | succ f ih =>
    intro e he
    show Bool.rec (motive := fun _ => ℕ)
      ((powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m) (1 % m) (Nat.beq e 0) = _
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp
    · rw [TernaryCheck.beq_false (by omega)]
      show (powModAuxF b m f (e / 256)) ^ 256 * b ^ (e % 256) % m = _
      rw [ih (e / 256) (by omega)]
      calc (b ^ (e / 256) % m) ^ 256 * b ^ (e % 256) % m
          = ((b ^ (e / 256) % m) ^ 256 % m) * (b ^ (e % 256) % m) % m := Nat.mul_mod _ _ _
        _ = ((b ^ (e / 256)) ^ 256 % m) * (b ^ (e % 256) % m) % m := by rw [← Nat.pow_mod]
        _ = (b ^ (e / 256)) ^ 256 * b ^ (e % 256) % m := (Nat.mul_mod _ _ _).symm
        _ = b ^ e % m := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']

theorem powModF_eq (b e m : ℕ) : powModF b e m = TernaryCheck.powMod b e m := by
  rw [TernaryCheck.powMod_eq]; exact powModAuxF_eq b m _ _ (Nat.lt_succ_self e)

theorem fermatF_eq (b r : ℕ) : fermatF b r = TernaryCheck.fermat b r := by
  unfold fermatF TernaryCheck.fermat
  rw [powModF_eq]
  cases Nat.beq r b <;> rfl

theorem notExcl_eq (r : ℕ) : notExcl r = !TernaryCheck.excl.contains r := by
  unfold notExcl
  by_cases h7 : r = 7
  · subst h7; rfl
  by_cases h17 : r = 17
  · subst h17; rfl
  by_cases h67 : r = 67
  · subst h67; rfl
  by_cases h83 : r = 83
  · subst h83; rfl
  by_cases h331 : r = 331
  · subst h331; rfl
  by_cases h661 : r = 661
  · subst h661; rfl
  rw [TernaryCheck.beq_false h7, TernaryCheck.beq_false h17, TernaryCheck.beq_false h67, TernaryCheck.beq_false h83, TernaryCheck.beq_false h331, TernaryCheck.beq_false h661]
  simp [TernaryCheck.excl, h7, h17, h67, h83, h331, h661]

theorem keepFOriginal_eq (r : ℕ) : keepFOriginal r = TernaryCheck.keep r := by
  unfold keepFOriginal TernaryCheck.keep
  simp only [fermatF_eq, notExcl_eq]
  cases Nat.blt 3 r <;> cases Nat.blt 661 r <;> cases TernaryCheck.excl.contains r <;>
    cases TernaryCheck.fermat 2 r <;> cases TernaryCheck.fermat 3 r <;>
    cases TernaryCheck.fermat 5 r <;> cases TernaryCheck.fermat 7 r <;> rfl



theorem small_true_of_keep {r : ℕ} (h : TernaryCheck.keep r = true) :
    FermatPrefilter.small r = true := by
  simp only [TernaryCheck.keep, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hr, _⟩, _⟩, h3⟩, h5⟩, h7⟩ := h
  apply FermatPrefilter.small_true_of_fermat (TernaryCheck.blt_iff.mp hr)
  · simpa only [TernaryCheck.fermat, Bool.or_eq_true, Nat.beq_eq, TernaryCheck.powMod_eq] using h3
  · simpa only [TernaryCheck.fermat, Bool.or_eq_true, Nat.beq_eq, TernaryCheck.powMod_eq] using h5
  · simpa only [TernaryCheck.fermat, Bool.or_eq_true, Nat.beq_eq, TernaryCheck.powMod_eq] using h7

theorem keepF_eq (r : ℕ) : keepF r = TernaryCheck.keep r := by
  unfold keepF
  rw [keepFOriginal_eq]
  cases h : TernaryCheck.keep r
  · cases FermatPrefilter.small r <;> rfl
  · rw [small_true_of_keep h]

#print axioms keepF_eq
end FastSharp
