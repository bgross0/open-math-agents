# Bounded direct keepLit cache feasibility scout

No Lean proof or benchmark was added by this scout. These Python values are untrusted candidate cache data and need kernel validation before proof use.

A source audit first confirmed that the earlier hot-190 mass cache was already a balanced binary-search `SevenRows.Tree`, not a linear list. Its exact lookup theorem is in `NumberMassCacheCore.lean`; the numerical first-50 benchmark in `NumberBranchCached.lean` used that balanced tree and was slower than baseline (109 versus 107 kernel seconds). Repeating balanced mass lookup is therefore not a new optimization.

The new Python scout measures a distinct idea: caching direct `keepLit` calls during uncached successor-row generation. It faithfully applies `jump D (2*m)` and the actual `N+1` bound, rather than charging every element of a full row. For each branch it counts a key once to approximate ideal local sharing, then ranks keys by the number of branches that query them. All 1,168 branch replays returned nonzero in 45.27 seconds; this independently implemented replay is not a proof.

There are 245,294 distinct fallback keys, 727,847 distinct branch/key pairs, and 3,079,550 raw calls. The top 128/512/1,024/2,048/4,096 keys cover 1.15%/3.54%/6.02%/10.04%/16.27% of the distinct branch/key pairs. JSON for 1,024 entries is 19,921 bytes; 4,096 entries require 78,897 bytes before Lean tree syntax, equality helpers and kernel table-validation proofs. Only 89 of the top 1,024 results are true. The parent certificate's 512 KiB source limit leaves insufficient space for broad coverage.

Decision: stop before a Lean benchmark. These coverage figures give no credible route to the requested roughly twofold overall speedup, particularly after lookup overhead. No shared source, checker, dependency cache or submitted proof was modified.

Limitations: the profile counts only fallback successor-generation `keepLit` calls, not internal `keepF` calls within pathMassF. Python runtime and guessed cross-call sharing do not model Lean kernel timings. Frequency coverage is not CPU-cost coverage; this is a feasibility screen, not a rigorous lower bound on every possible cache design.

Reproduce with `python3 profile.py SOURCE OUTPUT 1168`; the script needs sibling `path-mass-cache/query_profile.py` and `generate.py`. Original source SHA256 is recorded in `profile.json`.
