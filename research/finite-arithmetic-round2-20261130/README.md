# Finite arithmetic scouting, 2026-11-30 resumed sprint

These are **negative computational searches, not Lean proofs of the conjectures**. No proof was submitted from this scouting pass, and no points are claimed. Search output establishes only what the particular scripts examined. Source statement hashes are recorded separately; the Git catalogue snapshot used for screening was `62eca09b3c43b6915c7e87bc660b9fc18c3874b3`.

## Bounded numerical searches

| Target | Tested domain | Result |
| --- | --- | --- |
| A007675 and A024451 | Primorial endpoints p ≤ 100,000; candidate square prime divisors q ≤ 1,000,000 with q > p | No divisibility witness; 25.8 seconds |
| A362528 | Lucas indices 0 through 80; factor pairs of every positive Lucas difference involving index ≥2 | 146,560 generated collision values; none had four representations; 1.54 seconds |
| A045575 | 2 ≤ x ≤ 300, x < y ≤ 1,000; positive power differences | No bound violation among 253,849 cases; 12.3 seconds |
| A351876 | Initial states equal to cubes of 2,3,5,7-smooth products ≤10^18 | No qualifying witness; trajectory evaluation capped at 30 steps and 2,000 intermediate bits; see receipt for truncated cases |
| A398769 | All 1,431,655,764 decimal numbers with 1–15 digits from {3,5,7,9} | No digit-product/sum divisibility witness; 20.39 seconds |
| A351228 | n = p_i# · k, 1 ≤ i ≤ 18, 1 ≤ k ≤ 20,000 | No derivative/exponential equality except n=6 in 360,000 tested cases; 0.69 seconds |

The squarefree script uses exact uint64 modular arithmetic. Its largest intermediate is below 10^17, so uint64 does not overflow. For A024451 it tracks the numerator recurrence A ← pA+P, P ← pP for reciprocal sums of distinct primes. Included primes cannot divide the numerator, so the q>p restriction is appropriate. This is not a full squarefreeness check against unrestricted possible divisors.

The Lucas script enumerates u²-v²=L_j-L_i via positive factor pairs and records the resulting Lucas-plus-square representations. The sole omitted index pair {0,1} can only collide at the value 2, which has no representation from a later Lucas index.

The derivative script uses the exact arithmetic derivative recurrence D(ap)=a+pD(a), and D(Pk)=kD(P)+PD(k). A primorial multiple has zero mixed-radix digits below its first unused prime; its remaining primorial exponential is evaluated from k.

The digit-cube scan is deliberately resource bounded. A trajectory stopped by the step or bit cap is **not** certified never to reach 1. Its receipt distinguishes these stops from detected cycles. There is no kernel verification of any search result.

## Literature checks and discarded directions

Primary OEIS pages checked on 2026-11-30:

- https://oeis.org/A007675 : published squarefree conjecture, no new witness found here.
- https://oeis.org/A351228 : the arithmetic derivative equality conjecture matches the catalogue formulation. The published table already extends to three times the ninth primorial, so the structured primorial search avoids merely repeating a small initial interval.
- https://oeis.org/A323653 : Conjecture 3 states the A351458/multiperfect intersection claim; comments report screening 5,721 known and claimed multiperfect numbers. A small generic scan therefore has little expected value.
- A308617 catalogue source records checking through 10^8; that range was not repeated.

## Reuse and duplicate screening

526 changed/new E1052 proof files were compared with the 5,366-step registered tree. The normalized scan found 42 unique open matches; all had exact competing open/main proof PRs. No ancestor adapter or strict weaker-hypothesis match survived. Candidate lists, duplicate receipts, and scanner scripts are included to prevent repeated work. The duplicate evidence is a timestamped snapshot, not a claim that those PRs remain open indefinitely.

No dependency cache or Lean toolchain was modified during this scouting pass. The persistent private FormalConjectures checkout remains pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The previous timed-out insertion proofs were not retried.

The A398769 extension uses uint64 arithmetic, with all intermediate products bounded by `9^15 * 135 < 2^64`. The checked alphabet is sufficient for an odd counterexample without digit 1: any even digit would make the divisor even, and digit zero would make it zero. The result remains a bounded search, not a universal proof. The C++ program takes an optional digit limit (default 12, maximum 15); compile with `g++ -O3 -std=c++17`.
