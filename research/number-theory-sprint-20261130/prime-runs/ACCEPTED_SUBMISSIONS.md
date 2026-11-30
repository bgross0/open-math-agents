# Accepted prime-run submissions

The unmodified official checker accepted both exact catalogue targets with only `propext`, `Classical.choice`, and `Quot.sound`. Sources, prerequisite hash manifests, verdicts, pre-submit API registration snapshots, and immutable submission receipts are archived alongside each proof.

- E997 prime-interval surplus: PR #139972, registered 8 points. Local full check took 3m6s and peaked near 2.9 GiB.
- E427 Shiu arbitrary residue surplus: PR #140046, registered 8 points. Local full check took 2m10s and peaked near 2.6 GiB.

These are submitted, not yet merged or credited as of 2026-11-30 05:56 UTC. Do not add 16 to awarded points until the live ledger credits them.

The analytic prefix is reused from @Kay0k1 PR #94557, exact commit d8b929f90dcc9eda95faa88441bdcd96d7156a4c. All upstream credits and license notices are preserved. The counting adapter follows @caa1982 where applicable. Our generalized prime-run construction handles every coprime residue class and any prescribed index lower bound.

The additional 4-point E997 Shiu child passed the full official checker independently but must remain unsubmitted until the direct 8-point E997 parent is credited. A child-triggered reduction closure would otherwise record the parent first and prevent the later direct proof award.

Both exact submitted heads passed upstream CI by 06:01 UTC. Downloaded artifact verdicts were independently inspected; both report kernel acceptance and the three standard axioms. Full run/artifact metadata and verdicts are archived. Merge and ledger credit remain distinct and pending.

At 06:33 UTC, both 8-point PRs were still open and unmerged, and the E997 parent API had no credited solution. The 4-point child therefore remains unsubmitted.
