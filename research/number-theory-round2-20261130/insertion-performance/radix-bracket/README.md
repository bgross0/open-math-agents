# Final modular exponentiation bracket

Radices 4 and 64 use the same exact equivalence proof as the verified radix-16 variant. Both entire support prefixes and all 30 fixed paired-certificate numerical checks kernel compile. Only propext and Quot.sound are used by powModF_eq.

| Radix | Prefix wall (s) | Sample kernel (s) | Sample wall (s) |
| --- | ---: | ---: | ---: |
| 256 baseline | previously cached | 83.1 | 100.135 |
| 4 | 154.43 | 88.3 | 98.03 |
| 16 | 94.98 | 71.8 | 80.66 |
| 64 | 109.87 | 82.2 | 92.25 |

Radices 4 and 64 were run concurrently in separate module names and cgroups, each capped at 6 GiB and 4 CPUs; cache files and submitted proof sources were not mutated. These measurements do not justify the separate 890-branch full retry. Radix 16 is best of these settings but remains far short of the required margin. All optimization work is stopped; accepted submissions are unchanged.
