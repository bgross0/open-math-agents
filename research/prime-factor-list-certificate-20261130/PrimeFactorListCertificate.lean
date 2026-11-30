import Mathlib

namespace SprintCertificates

theorem prime_factor_list_certificate (N d : ℕ) (L : List ℕ)
    (hprod : L.prod = N)
    (hcong : ∀ q ∈ L, Nat.Prime q ∧ d ∣ q - 1) :
    ∀ p : ℕ, Nat.Prime p → p ∣ N → d ∣ p - 1 := by
  subst N
  induction L with
  | nil =>
      intro p hp h
      exact (hp.not_dvd_one (by simpa using h)).elim
  | cons q L ih =>
      intro p hp h
      rcases hp.dvd_mul.mp (show p ∣ q * L.prod from h) with hq | hL
      · rcases (Nat.dvd_prime (hcong q (by simp)).1).mp hq with h1 | heq
        · exact (hp.ne_one h1).elim
        · subst p
          exact (hcong q (by simp)).2
      · exact ih (fun r hr => hcong r (by simp [hr])) p hp hL

#print axioms SprintCertificates.prime_factor_list_certificate
end SprintCertificates
