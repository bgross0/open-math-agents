# Three dyadic-residue specializations

These exact catalogue steps specialize the disjunction in @maxkrut's merged proof, PR87648 (commit f99a8696002db3a569ce69caae8c031e47af10bd). Original credits remain in each source; @bgross0 added the final specialization adapters. No new claim about all unitary perfect numbers is made.

Exact target prefix:
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R2.H2.R1`

H1, H2, H3 respectively assume the 2-adic valuation modulo 2^34, 2^35, 2^36 equals 2^33, 2^34, 2^35, with the inherited unitary-perfect and repeated-prime hypotheses. They prove a uniform upper bound for that valuation.

All three unchanged source files passed the unmodified official checker. H3 was independently checked by the number_theory worker in its private pinned environment. The axiom audit reports only propext, Classical.choice, Quot.sound. All three remote CI verdicts also accepted their exact targets with standard axioms only. The ci-audit.json file ties each run to its immutable submission commit, source hash, and downloaded artifact hash. Receipt JSON files record submission commits, PRs, source sizes, hashes, and exact checker targets.

Environment: Lean4.33.1, formal-conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib0df444a360eaa60ab8c11dca51a86af692955474. Per-check scope MemoryMax6GiB, MemorySwapMax0, CPUQuota400%, core dumps disabled. Dependencies were cached persistently. An isolated sparse checkout retained the complete recursively verified import closure, tools, and data; private generated source directories used tmpfs. Official tools were not modified. This reduced warm setup to about18seconds; the full400KB candidate took roughly3minutes to kernel-check. A TasksMax128 restriction caused one H3 infrastructure failure; retrying with the manager's normal task limit passed unchanged.

As of2026-11-30 05:42UTC, these are registered one-point steps with locally accepted proofs and submitted PR138808, PR139046, PR139230 pending merge. No merged acceptance or credited points are claimed by this record. The earlier smooth-cube proof's unregistered R4 ancestry remains separately documented and must not be counted as earned points.
