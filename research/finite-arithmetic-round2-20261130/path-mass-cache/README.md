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

## Focused structural operation profile

`operation_profile.py SOURCE OUTPUT [BRANCH_LIMIT] [no-profile]` instruments the independent replay and stops between branches after 55 seconds. Default mode also records Python cProfile data. It does not edit or compile any Lean source.

The first 50 branches completed in 4.98 seconds with cProfile. A broader run without cProfile stopped at the 55-second budget after 992 branches; every replayed check returned nonzero. The remaining 176 branches were not replayed in this instrumented run.

| Metric | First 50 branches | First 992 branches |
| --- | ---: | ---: |
| Search nodes visited | 8,994 | 178,924 |
| Candidate lists sorted | 8,954 | 177,964 |
| Candidates | 53,850 | 1,134,345 |
| Mean / maximum candidate list length | 6.01 / 36 | 6.37 / 52 |
| Full insertion-sort comparisons | 145,434 | 3,177,537 |
| Full stable merge-sort comparisons | 105,779 | 2,305,072 |
| Distinct (branch, leaf-query) pairs | 39,894 | 785,989 |
| Linear leaf comparisons for distinct queries | 336,648 | 6,414,888 |
| Binary leaf comparisons for distinct queries | 133,618 | 2,564,395 |
| Distinct (branch, fallback keep-query) pairs | 30,164 | 621,592 |
| Direct ceiling divisions outside memoized path masses | 193,666 | 4,340,191 |

Interpretation: fully sorting these mostly small lists with the conventional stable merge algorithm saves about 27.5% of comparisons. Balanced leaf lookup saves about 60% of threshold comparisons and many more comparisons in absolute terms. This suggests a more promising benchmark, not a guaranteed kernel speedup.

Important limitations:

- The exact sort comparison count concerns fully sorting the observed lists. Lean's lazy reduction may demand only a short sorted prefix; the search examines about two candidates per list on average.
- The merge comparator count uses a standard stable contiguous-halves algorithm. It may differ from a particular Mathlib implementation.
- Leaf counts include both raw calls and ideal per-branch distinct-key sharing in the JSON receipt. Actual kernel expression caching may fall between these models.
- Python uses global memoization and native integer/list operations. Its cProfile timings are not estimates of Lean kernel time. In particular the Python fallback-row helper constructs the entire row through 2^66; the actual Lean generator starts at `jump D (2*m)` and stops at `N+1`. The explicit fallback counters model this narrower interval, while cProfile time for the Python full-row helper does not.
- A `keepF` query is not necessarily a complete four-base Fermat test: range/exclusion checks and failed bases can stop it early.
- Parent-candidate scan counts are given with and without sharing, because the Python replay precomputes these lists once per node whereas kernel reuse depends on expression sharing.

The two operation receipts and the first-50 cProfile text are archived under `operation-profiles/`. No heavy Lean job was launched by this profiling workstream.
