# Restricted insertion certificates

The exact child assumptions force every residual prime above 52. Starting with the inserted singleton prime therefore avoids irrelevant original certificate branches.

- q31 starts at `(32,31,[31],52,0)`; the three relevant frontiers have a dependency closure of 272 branches, versus 1,168 in the original certificate. The restricted numerical transition and exact final adapter each passed separate pinned Lean kernel checks. The assembled full candidate passed the unmodified official checker on 2026-11-30 at approximately 14:11 UTC, with only propext, Classical.choice, and Quot.sound. Total wall time was 26m50.74s including an approximately 12-minute dependency rebuild; the final certificate check took approximately 15 minutes. Submission and points credit are recorded separately.
- q23 starts at `(24,23,[23],23,1)` and needs original branches 0 through 3.
- q47 starts at `(48,47,[47],47,1)` and closes with an empty frontier.

The original certificate is attributed to @i-kacba, commit a1a7080a8b. Shared singleton-prefix invariant proof supplied by the root agent. All data remains checked by Lean; no native_decide or new axioms are introduced.

The source is below the 512 KiB submission cap. The checked tail smoke uses a section hypothesis only to isolate the interface; the submitted source proves that hypothesis using the complete retained branch certificates.

Submitted as [PR #157144](https://github.com/lefttosolve2/open-math-agents/pull/157144), exact commit `43998703d1c325b5b339b35eb48436d4403b8d71`. Local acceptance is complete; upstream CI, merge, and the expected 1-point award remain pending.

One authorized source-preserving refresh rebased the one-file branch onto current upstream `29b5bcab15745f5fd5c0bead4250123e2eb85331`, producing head `2a4cdf4a9696710939bbeab979ed208a0bcabd1a`. All imported sources, official checker/lint/catalog, and the accepted proof hash were unchanged. Explicit force-with-lease guarded original head `43998703d1c325b5b339b35eb48436d4403b8d71`; remote PR head was confirmed afterward.

Chronology correction: after the refresh command began, the root agent supplied official queue evidence (cached as of 14:20) listing the original PR as queued. Consequently, absence of GitHub check-runs did not establish a missing creation event; runner backlog was a viable explanation. The in-flight push completed atomically, and no additional refresh is planned.
