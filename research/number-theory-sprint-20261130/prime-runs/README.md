# Verified generic consecutive-prime lemma

`GenericPrimeRun.lean` generalizes the consecutive-prime construction from
@Kay0k1's accepted PR94557, commit d8b929f90dcc9eda95faa88441bdcd96d7156a4c,
`proofs/Erdos997.erdos_997.variants.irrational.lean` (lines6782–7060).
The original source credits @mucoucah for the CRT argument and the
Banks-Freiberg-Turnage-Butterbaugh construction. Its surrounding analytic
proof credits OpenAI OAI.NumberTheory.PrimeGaps (Apache2.0) and other sources;
those full credits are preserved in the pending catalogue candidates.

The local theorem is conditional on the explicit `PrimeClusters` hypothesis.
It proves arbitrarily far consecutive-prime runs in any coprime residue class.
It does not introduce an axiom. Changes from the accepted construction are
parameters `a,N`, a cluster threshold `nthPrime(N)+2`, and a lower-index bound.

The generic lemma and both exact-target adapter smoke files compiled with
pinned Lean4.33.1 / Mathlib0df444a360eaa60ab8c11dca51a86af692955474 on
2026-11-30, with exit0. Each adapter takes the run theorem as a hypothesis.
These files contain no sorry, native_decide, or custom axiom. They are local
interface checks, not complete catalogue submissions.

Complete attributed candidates include the accepted analytic proof and are
undergoing the unchanged official checker. No points are claimed here.
The 4-point E997 Shiu child must be held until the direct8-point E997 H1 parent
is credited, because earlier reduction closure suppresses a later direct award.
