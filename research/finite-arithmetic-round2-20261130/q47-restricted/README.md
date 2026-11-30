# q47 restricted certificate

Exact target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1.H3`.

The registered one-point step is proved with the explicit bound `B = 2^66`. Inserting 47 restores the balance for the seven-threes data. The singleton invariant starts the certified search at `(48,47,[47],47,1)`. This state closes with an empty frontier: none of the 1,168 branches in the general certificate are needed. The proof reuses @i-kacba's accepted support and soundness machinery from commit `a1a7080a8b`, with attribution retained in the source. The restricted certificate, singleton invariant and balance adapter are by bgross0's parallel research agents.

## Verification

The unmodified official checker at upstream `b34f7ca5b9757aa7a00dbd4ee4c11f2c28bcefc6` accepted the exact source (all checker and dependency bytes match the checked b31ec0b3 base). Axioms: `propext`, `Classical.choice`, `Quot.sound` only. No sorry, native_decide, or custom axioms. Corrected source SHA256: `6f10e66cd6668a3f2323488366280d52c989cbe76a58987d0f8ef400ffe7cab9` (312725 bytes).

Warm full checker: 111.15 seconds wall, 169.83 seconds user CPU, 13.99 seconds system CPU. Scope: 6 GiB MemoryMax, swap disabled, CPUQuota 400%, LEAN_NUM_THREADS=4, TasksMax=1024, core dumps disabled. The raw time log retains its RSS accounting; cgroup memory was observed around 2.1 GiB during the successful run. The dependency cache was preserved and regenerated sources remain durable. No changes to Mathlib or the toolchain.

Pins: formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Lean 4.33.1. The first pass rebuilt the ancestry after an upstream checker option change, then rejected only a duplicate scratch `Inv` declaration; removing that redundant definition produced the accepted source. Both receipts are retained.

This is a proof of the exact finite-bound hypothesis, not the general parent or full conjecture. Submission and awarded points are tracked separately; local acceptance alone awards nothing.

## Submission

PR [#156979](https://github.com/lefttosolve2/open-math-agents/pull/156979), immutable head `caab57f91d55aa4d8735014f41a61329b0d4e52d`. Submitted 2026-11-30; official CI and upstream merge pending. Eligible value is one point; credited points remain zero pending acceptance. Lease released with reason submitted.

At 14:21 UTC the PR still had no workflow. One authorized source-preserving rebase onto `a050c7a3f4a929b74f4e5784329f1a7ffdffc12b` refreshed the head to `79e3b2f77bde8005963b5999cc89fc4fd4c5d8f9`. Every dependency/checker byte and the accepted proof SHA256 were verified unchanged. The force push used an explicit lease on the original head. No repeated synchronization nudges are planned.
