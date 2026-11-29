import SevenDescent
import OddCorePublic

/-! # Prime dyadic seed restrictions at the exact odd core 3⁷

The imported `OddCorePublic.lean` is the unchanged reduction by @jakubkrcmar,
PR 68489. The exact Git blob is 41d1e163209e23dab8725a5f4d95f706561e1854.
Save the following pinned file next to this one under that module name:
https://raw.githubusercontent.com/jakubkrcmar/open-math-agents/8ec3569f6e7e907b81c2815c0e76e09d94ee1b9b/reductions/Erdos1052.erdos_1052.R2.H2.R16.lean
Compile the two imports and this file in the pinned formal-conjectures environment.
-/

namespace OMA.SevenDescent

private theorem oddCriterion : OddCriterion := by
  intro a h odd
  obtain ⟨P,hP⟩ := balance_of_realized h
  exact Core2187Odd.of_balance odd hP.primes hP.equation

/-- At any odd dyadic exponent in this family a prime Wagstaff cofactor
requires a twin-prime exponent pair and a composite preceding cofactor. -/
theorem wagstaff_restriction {n : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (odd : Odd (padicValNat 2 n)) (prime : (W (padicValNat 2 n)).Prime) :
    let a := padicValNat 2 n
    Realized (a-2) ∧ a.Prime ∧ (a-2).Prime ∧ a%6=1 ∧
      1<W (a-2) ∧ ¬ (W (a-2)).Prime := by
  let a := padicValNat 2 n
  change Odd a at odd
  change (W a).Prime at prime
  change Realized (a-2) ∧ a.Prime ∧ (a-2).Prime ∧ a%6=1 ∧ 1<W (a-2) ∧ ¬ (W (a-2)).Prime
  have h : Realized a := ⟨n,up,rfl,seven,rep⟩
  obtain ⟨P,hP⟩ := balance_of_realized h
  have lb := hP.lower
  let b := a-4
  have eq4 : a=b+4 := by dsimp [b]; omega
  have eq2 : a-2=b+2 := by omega
  have ob : Odd b := by obtain ⟨u,hu⟩ := odd; exact ⟨u-2,by omega⟩
  have ob' : Odd (b+2) := by obtain ⟨u,hu⟩ := ob; exact ⟨u+1,by omega⟩
  rw [eq4] at h prime
  obtain ⟨smaller,high,low,res⟩ := twin_exponents oddCriterion (b:=b+2) h ob' prime
  have nogap := exclude_double oddCriterion h ob
  have pw : (2:ℕ)^4 ≤ 2^(b+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [eq2,eq4]
  exact ⟨smaller,high,low,by omega,by unfold W; omega,fun hv => nogap ⟨prime,hv⟩⟩

/-- When the entire seed at a power-of-two exponent 2^k is prime, removing
it gives a UPN at the Mersenne exponent 2^k-1. Both 2^k-1 and k are prime. -/
theorem fermat_restriction {k : ℕ} (h : Realized (2^k))
    (prime : (2^(2^k)+1).Prime) :
    Realized (2^k-1) ∧ ((2:ℕ)^k-1).Prime ∧ k.Prime := by
  obtain ⟨P,hP⟩ := balance_of_realized h
  have lb := hP.lower
  have hk : 0<k := by by_contra! zero; have := Nat.eq_zero_of_le_zero zero; simp_all
  let b := 2^k-1
  have eqn : b+1=2^k := by dsimp [b]; omega
  have state : Balance (b+1) P := eqn ▸ hP
  have power : (2:ℕ)^3 ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide) (by omega)
  have seed : 2^(b+1)+1=1*(2^(2^k)+1) := by rw [eqn,one_mul]
  have smaller := (state.erase_seed prime (by omega) (by decide : 1+1=2^1) seed).2.realized
  have even : 2∣(2:ℕ)^k := dvd_pow_self 2 (by omega)
  have ob : Odd b := Nat.odd_iff.mpr (by omega)
  have mers := oddCriterion smaller ob
  exact ⟨smaller,mers,Nat.Prime.of_mersenne mers⟩

end OMA.SevenDescent
