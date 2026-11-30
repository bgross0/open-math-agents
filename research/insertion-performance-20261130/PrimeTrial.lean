import Mathlib

namespace PrimeTrial

def divisors : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
def filter (r : Nat) : Bool := divisors.all (fun b => (r == b) || (r % b != 0))

theorem filter_of_prime {r : ℕ} (hr : r.Prime) : filter r = true := by
  simp only [filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  intro b hb
  by_cases h : r = b
  · exact Or.inl h
  · right
    intro hmod
    rcases (Nat.dvd_prime hr).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | heq
    · subst b
      simp [divisors] at hb
    · exact h heq.symm

#print axioms filter_of_prime
end PrimeTrial
