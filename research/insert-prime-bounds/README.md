# Prime insertion balance adapters

Status at 2026-11-30 05:47 UTC: the general candidate has NOT passed the official checker. It was rejected with `timeout: over 30 minutes`; no PR was submitted for it. All four exact small adapters kernel-compiled against an explicit parent-bound hypothesis (ordinary theorem parameters, no new axioms). Full child certificate checks are independently in progress.

The candidates insert prime 23, 31, or 47 into a residual support and apply the accepted seven-threes bound. The original 9,119-line certificate is copied with attribution to @i-kacba from accepted PR87358, commit a1a7080a8b50dd378605b0b97520415e0d910750. Original successful CI compile/audit took 1,619 seconds; this local expanded general proof exceeded the unchanged official 1,800-second final proof timeout. No theorem acceptance is claimed.

The exact candidate bytes and hashes are preserved under `candidates/` and `candidate-sha256.json`. The smoke files under this directory verify only the new implication from a parent-bound hypothesis. They do not replace full certificate verification.

`checks/` records the official timeout verdict, runtime details, source import closure hashes, and adapter smoke diagnostics. The private environment pins formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, and Lean 4.33.1. Imports were built before final verification. Only the outer job wrapper was paused to exclude cold import time; the official proof timeout remained active and produced the recorded rejection. Maximum cgroup limit was 10 GiB, swap disabled.

All four targets were registered, unsolved, unblocked, and listed at one point each. Exact pending-PR search at 05:35 UTC found none. These eligibility observations are historical, and no points are claimed.
