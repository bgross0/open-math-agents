import SevenSeed7933
import No243Upstream

/-!
# The exponent-seven obstruction with its exponent-five premise discharged

`No243Upstream` is the unchanged Lean source of @nocluetoday's
PR 52334, compiled locally under this module name. Its Git blob is
`229a7889b319389a3f07767ebe886f73519b553c`. The pull request's exact head
is `437342f54bc5f1b4e2771b7175215298c7bbe742`.

Pinned source of the prerequisite
https://raw.githubusercontent.com/nocluetoday/open-math-agents/437342f54bc5f1b4e2771b7175215298c7bbe742/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean

Save it as `No243Upstream.lean` next to this file. Compile the prerequisite,
then `SevenSeed7933.lean` and this module in the pinned formal-conjectures
environment with the two imported reduction modules built. The file SHA-256
is `d3f85643471af35349d657eea693c88cafba7cb52defbf98adf7545acc73160e`.
-/
namespace OMA.SevenTransfer

/-- A unitary perfect number with sole repeated odd component 3^7 has the
prime 31, one immediate supplier, and exactly one residual seed prime whose
successor chain reaches 31. This seed prime is at least 7933. -/
theorem seventh_component {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7) :
    31 ∣ n ∧ (∃! p, p ∈ ordinary n ∧ 31 ∣ p+1) ∧
    (∀ p ∈ ordinary n, 31 ∣ p+1 → (p=61 ∨ 433≤p) ∧ ¬ 31^2 ∣ p+1) ∧
    ∃ r ∈ residual n, r.Prime ∧ r ∣ n ∧ r ∣ 2^(padicValNat 2 n)+1 ∧
      Relation.ReflTransGen (Parent (residual n)) 31 r ∧ 7933 ≤ r ∧
      ∀ s, s ∣ 2^(padicValNat 2 n)+1 → Relation.ReflTransGen (Parent (residual n)) 31 s → s=r :=
  seven_obstruction FiveClosure.exponent_five_excluded h hs he

/-- The numerical divisibility consequence for every such number. -/
theorem large_common_prime {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=7) :
    31 ∣ n ∧ ∃ r, 7933 ≤ r ∧ r.Prime ∧ r ∣ n ∧ r ∣ 2^(padicValNat 2 n)+1 := by
  obtain ⟨h31,_,_,r,_,prime,dn,ds,_,bound,_⟩ := seventh_component h hs he
  exact ⟨h31,r,bound,prime,dn,ds⟩

end OMA.SevenTransfer
