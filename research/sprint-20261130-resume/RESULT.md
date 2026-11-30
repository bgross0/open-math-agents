# Three-hour sprint result, 2026-11-30

Twenty exact catalogue submissions, worth 50 potential points, passed the unmodified local official checker. Fifteen submissions worth 45 points also have independently inspected upstream acceptance artifacts. The live profile fetched at 15:24 UTC still showed one credited point. A conditional total of 51 requires all submitted steps to receive first-proof credit; it is not an awarded score.

This resumed sprint added ten submissions worth 17 potential points to the previous ten worth 33:

| Work | New submissions | Potential points | Points with upstream acceptance |
| --- | ---: | ---: | ---: |
| Merikoski zero-limit | 1 | 8 | 8 |
| Singleton insertion certificates q23, q31, q47 | 3 | 3 | 2 |
| Fourier-energy exact-step adapters | 5 | 5 | 2 |
| Green14 restricted coloring certificate | 1 | 1 | 0 |

The latest submission is [Green14 PR158909](https://github.com/lefttosolve2/open-math-agents/pull/158909). Its complete official check took 27m27.13s. All submitted proofs have the exact target guard and only propext, Classical.choice and Quot.sound; no sorry, native_decide or additional axioms were used. These are exact catalogue steps, not claims to have solved the corresponding full open conjectures.

Six further verified child points remain held until their eight-point direct parents receive credit. The A344620 finite theorem is verified, but its reduction parent PR119934 was still open at the 15:17 check. No reliable merge or award ETA is available. The 17-point Kourovka finite target was not submitted: another active lead was already implementing the same certificate. Its numerical witnesses and a separately kernel-verified generic factor-list lemma are preserved without counting them as a completed catalogue proof.

All agent developments are integrated on `sprint/fixed-support-20261130`. The exact hashes and PRs are in `../sprint-20261130/SUBMISSIONS.json`; all twenty archived submitted sources match that ledger. The pinned environment remains Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Dependency caches and generated module directories remain persistent. No research verification scope was running at the final resource check.
