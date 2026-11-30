# Verified minimum-degree adapter

Target: `Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R1.H2.R2.H1`.

The proof adapts @jleguina's accepted minimum-degree pruning proof. The registered target differs only in the bound density variable name. The unmodified official checker accepted the exact target on 2026-11-30; the axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. The check took 2m56s and peaked at 1.9GiB cgroup memory.

No pull request was submitted. A final duplicate check found competitor PR137649, created at 04:48:04 UTC while our checker was running. Its 68-line proof independently implements the same minimum-degree pruning argument; CI was still running when this archive was recorded. Our exact API check confirmed the target was registered, unsolved, unblocked, and worth 1 point. This archive earns no points.

Environment: Lean4.33.1; formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Dependency caches are preserved.
