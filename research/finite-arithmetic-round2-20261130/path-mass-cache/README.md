# Path-mass and row-cache profiling

This directory contains untrusted Python-generated candidate cache data and performance profiles for the previously timed-out insertion certificate. **It contains no new accepted theorem.** Lean must check each cache entry against the original function before any proof may use it. The checker and number-theory agent's Lean sources were not edited by this workstream.

Input: `research/number-theory-sprint-20261130/q31-pruned/solution.lean` in the number-theory worktree, SHA256 `8de907e5b8eb668e9dd1226a293fa9e51719464d9162107412090a227d31a95d`.

`generate.py SOURCE --output DIR` implements exactly the `keepF`, `scanF`, and `pathMassF` arithmetic. In particular, `keepF` is the four-base Fermat predicate with the six explicit exclusions; it is **not replaced by a primality test**. It generates values of `pmLit (2^106) r = pathMassF (2^106) 4 3 r`, as JSON pairs and balanced `SevenRows.Tree` expressions whose node values are singleton mass lists.

`query_profile.py SOURCE DIR [BRANCH_LIMIT]` replays the 1,168 branch checks in Python to collect actual candidate-parent queries. All returned nonzero, but this is only a consistency check of an independent implementation, not kernel verification. The complete replay took about 38 seconds and visited 211,287 search nodes. It saw 1,765,216 mass queries, 14,133 distinct keys, and 118,477 distinct (branch, key) pairs.

| Cache selection | Entries | Tree bytes | Coverage |
| --- | ---: | ---: | --- |
| Original row outputs at most 1,000,000 | 190 | 8,172 | 6.08% of mass calls |
| Most frequent mass calls | 190 | 8,170 | 53.57% of mass calls |
| Most frequent distinct branches | 190 | 8,173 | 34.93% of distinct branch/key pairs |
| Most frequent distinct branches | 512 | 22,017 | 51.86% of distinct branch/key pairs |
| Most frequent distinct branches | 1,024 | 44,029 | 64.90% of distinct branch/key pairs |

The first 50 branches are reasonably representative: the 190-call-frequency cache covers 54.04% of their calls and 35.36% of their distinct branch/key pairs. Consequently, a negative first-50 benchmark should not be dismissed as an obvious sampling artifact. The number-theory agent reported 109 kernel seconds with the hot-190 mass cache versus 107 seconds for the baseline; these timings were reported by that agent, not independently reproduced here. No full expensive run was started by this workstream.

`cost_profile.py` estimates per-key cost by counting the Fermat base tests and weighting squared argument bit lengths. Its weighting is explicitly heuristic, not kernel timing. It recomputes all 14,133 mass values independently of the global memoization used by the generator and checks they agree.

The row profile also found 35,915 dynamically generated keys absent from the existing 1,024-row table. Their reuse is diffuse: the top 32/64/128/256 uncached row keys cover only 1.78%/3.18%/5.56%/9.47% of distinct fallback branch/key pairs. The generated `row-hot-*` data contains complete `fullRow 66 (2*m)` values up to 2^66, suitable for verification with the existing generic row-table theorem, rather than values truncated to one search interval.

All tree expressions use a balanced tree sorted by numeric key. No claim is made that cache tables cover all queries: their intended implementation retains the original function as fallback. Detailed full profiles are compressed with deterministic gzip timestamps; their JSON originals are ignored because they remain regenerable local analysis outputs.

After profiling, `select_caches.py` reproduces all frequency-selected JSON and tree variants. An optional branch limit of 50 produces the smaller benchmark distribution in a separate output directory. `cost_profile.py` generates the cost-selected variants. Compressed profiles can be read directly by the selector.
