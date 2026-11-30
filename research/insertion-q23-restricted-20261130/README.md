# Restricted q23 insertion certificate

The exact registered one-point catalogue step is proved with the explicit bound `2^66`. The accepted source inserts 23 into the residual support, extracts `BalanceProfile.Data 11 7 (2^66)`, proves the singleton prefix invariant, and applies a kernel check from `(24,23,[23],23,1)` using only four original leaf branches. It neither assumes nor evaluates the full general-root certificate.

The structural framework and leaf certificates retain attribution to @i-kacba, commit `a1a7080a8b`. Root supplied the independently checked singleton invariant; NT discovered and kernel-tested the restricted numerical state. This file integrates the exact catalogue adapter and passes the unchanged official checker with only the standard three axioms.

The first iteration failed solely because the singleton helper was copied without its namespace-opening line. Its rejected source and verdict are explicitly archived; the accepted source is `solution.lean`. The successful check took 2m8.832s wall, 3m21.654s CPU, 3.4 GiB peak charged memory after the initial dependency rebuild. All persistent caches were preserved. No new custom tactic, sorry, native_decide, or unsupported axiom is used.

The registered value is one point; local checker acceptance is not credited points. Submission and remote CI receipts are recorded separately as they become available.

Submitted as PR #156989 at exact head `8a5be8e0164cb9737a6f79d1e124fa2caaa219a6`. Upstream CI and merge remain pending; no credited point is claimed. The desk lease was released as submitted. GraphQL returned HTTP 502, but an exact-head REST query confirmed the PR exists.

Upstream CI run [46435994269](https://github.com/lefttosolve2/open-math-agents/actions/runs/46435994269) succeeded at 14:18 UTC on the exact submitted head. Downloaded artifact 15387403183 names the exact target and reports kernel acceptance with only `propext`, `Classical.choice`, and `Quot.sound`. The delayed opened event eventually triggered normally; no synchronize commit, rebase, or source change was needed. Merge and ledger credit are separate and remain unclaimed.
