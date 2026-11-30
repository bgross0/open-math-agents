import Mathlib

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

#print axioms small_true_of_fermat
end FermatPrefilter
