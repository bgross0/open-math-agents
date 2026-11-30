# Reciprocal-product bounds, 2026-11-30

The official pinned checker accepted both the general ratio-bound target and its power-of-four adapter. Both audits used only `propext`, `Classical.choice`, and `Quot.sound`.

The first exact target, `Erdos1052.erdos_1052.R2.H2.R8.H1.R1.H1.R1.H2`, was checked successfully but not submitted because PR136844 appeared during the cold dependency build and passed CI. Its source and checker receipt are preserved here. The sibling integral bound also acquired a competing accepted-CI proof, PR136963, so no duplicate was submitted.

The power-of-four adapter `Erdos1052.erdos_1052.R2.H2.R5.H2.R1.H1.R1.H2` was submitted as PR137114 from commit `ab4d885a1863c1b0a4321d9d188759a799f74fa2`. Its source is in `proofs/`. At submission, the exact target and its ancestors had no accepted proof on main, and the exact-title pending search returned zero competitors.

A subsequent scoring audit by the coordinating agent determined that reduction branches beyond the registration cap are not eligible for automatic points. These targets appear to belong to excluded branches. Therefore no points are claimed or expected without contrary authoritative registration evidence. The API's displayed 39 points is an ancestor fallback, not a valid leaf award. A local accepted proof, successful CI, upstream merge, and awarded points are separate outcomes.

Environment: formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; Lean 4.33.1. Checker was the repository's unmodified `tools/check.sh`, with four threads and a 6 GiB systemd memory limit, swap disabled for the process. Shared dependency caches were preserved.

Attribution: the Dickson maximum argument adapts `BoundedWeightGap.tuple_gap` by @futurum-dev from the accepted proof `Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H2`.
