# Kourovka finite target: numerical audit only

Exact target: `Kourovka.20.51.kourovka_20_51.R2.H1.R2.H1`.

The API listed this registered unsolved step for 17 points at 15:27 UTC on 2026-11-30. Exact pending-PR search returned zero, but the desk assignment reported an active lead, kasugan0-haruka, since 15:22 with the same finite witness/factorization plan. We stopped before full proof development and released the helper lease; `release.json` records success. No proof was submitted and no points are claimed.

Two independent numerical computations agree on all 166 prime inputs 3 < t <= 1000. The largest witness d is 19. The table checks the finite arithmetic criterion, but has not been accepted as a complete Lean theorem and is not presented as one. `witnesses.json` records prime factors with multiplicities; `independent-witnesses.json` records the independently computed expanded lists. Their normalized rows match exactly.

The exact assignment, active-lead note, API response, search and release are preserved for audit. Generic factor-list lemmas developed separately remain reusable and do not establish this catalogue step by themselves.
