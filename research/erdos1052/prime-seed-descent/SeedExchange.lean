import Mathlib

/-! # Rigidity of a one-prime change of the odd part

The two unitary Euler product identities share the positive numerator X
and denominator Y for the retained odd part. If increasing the dyadic
exponent by k adds one simple odd prime q, then k is one or two. The
arithmetic argument does not require the primality of q.
-/

namespace OMA.SeedExchange

/-- A Mersenne number with index at least three divides no number 2^a+1. -/
theorem mersenne_obstruction {k a : ℕ} (hk : 3≤k) : ¬ (2^k-1) ∣ (2^a+1 : ℕ) := by
  intro dv
  let m := (2:ℕ)^k-1
  have base : 1 ≡ (2:ℕ)^k [MOD m] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))).mpr (dvd_refl m)
  have cyc : 2^(a%k) ≡ (2:ℕ)^a [MOD m] := by
    conv_rhs => rw [←Nat.mod_add_div a k,pow_add,pow_mul]
    simpa using (base.pow (a/k)).mul_left (2^(a%k))
  have eqn := (cyc.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr dv)
  have d := Nat.modEq_zero_iff_dvd.mp eqn
  have exp := Nat.mod_lt a (by omega : 0<k)
  have le : (2:ℕ)^(a%k) ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have four : (2:ℕ)^2 ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have step : (2:ℕ)^k = 2^(k-1)*2 := by
    rw [←pow_succ]; congr 1; omega
  have too_big := Nat.le_of_dvd (by positivity) d
  dsimp [m] at too_big
  omega

/-- Any two unitary product identities differing by one simple odd
factor q and a positive dyadic shift obey one of these two exact relations. -/
theorem single_factor_shift {b k q X Y : ℕ} (hk : 0<k) (positive : 0<X)
    (low : (2^b+1)*X=2^b*Y)
    (high : (2^(b+k)+1)*(q+1)*X = 2^(b+k)*q*Y) :
    (k=1 ∧ q=2^(b+1)+1) ∨ (k=2 ∧ 3*q=2^(b+2)+1) := by
  have comparison : (2^(b+k)+1)*(q+1)=(2^b+1)*2^k*q := by
    apply Nat.eq_of_mul_eq_mul_right positive
    calc (2^(b+k)+1)*(q+1)*X = 2^(b+k)*q*Y := high
      _ = 2^k*q*(2^b*Y) := by rw [pow_add]; ring
      _ = (2^b+1)*2^k*q*X := by rw [←low]; ring
  have pos : 0<(2:ℕ)^k := by positivity
  have sub : (2^k-1:ℕ)+1=2^k := by omega
  have eqn : (2^k-1)*q=2^(b+k)+1 := by
    rw [pow_add] at comparison ⊢
    nlinarith only [comparison,congrArg (fun x : ℕ=>x*q) sub]
  have dvd : (2^k-1:ℕ)∣2^(b+k)+1 := ⟨q,eqn.symm⟩
  have small : k≤2 := by by_contra! large; exact mersenne_obstruction large dvd
  rcases (by omega : k=1 ∨ k=2) with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using eqn⟩
  · exact Or.inr ⟨rfl,eqn⟩

end OMA.SeedExchange
