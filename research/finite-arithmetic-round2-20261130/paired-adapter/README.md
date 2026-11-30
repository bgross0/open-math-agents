# Conditional paired-prime adapter

This isolated smoke test is **not a complete solution** and was not submitted. It proves the exact catalogue paired target from two explicit `SharpCheck.Refuted` hypotheses, for states `(1152,1081,[47,23],562,2)` and `(1536,1457,[47,31],106,1)`. The latter spent value is 1, since `v3(32)=0` and `v3(48)=1`.

The adapter proves a generic filtered-prefix invariant for a union of finite sets, specializes its rational weight/top set/spent fields to the concrete pairs, restores the original eleven-power balance by multiplying the inserted primes, and invokes `BalanceProfile.extract` with the explicit bound `B=2^66`. The unique-donor hypothesis is unnecessary for this stronger implication.

Kernel smoke test exited 0 with only `propext`, `Classical.choice`, and `Quot.sound`. No sorry or custom axiom was used. Its two refutation assumptions are ordinary explicit theorem parameters, not asserted axioms. Both source and exact log are retained; `receipt.json` pins the copied prefix artifact used in the independent private FC. The prefix provides the accepted certificate's support interfaces and is the same mathematical source used in the singleton proof, originally credited to @i-kacba. The new union/pair adapter is by bgross0.

The remaining work is a complete efficient certificate for the supplied refutation hypotheses, followed by an unmodified official checker run, fresh eligibility checks, and submission. No complete paired-target proof or points are claimed here. In particular the large 890-branch closure was not rerun.
