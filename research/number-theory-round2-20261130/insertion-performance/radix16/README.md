# Exact radix-16 modular arithmetic experiment

Changed only the 22 occurrences of radix 256 in FastSharp's modular exponentiation definition and its correctness proof to radix 16. The reference TernaryCheck.powMod remains unchanged at radix 256. The whole support prefix, table validations, and FastSharp.powModF_eq compile; the equality theorem uses only propext and Quot.sound.

The exact same deterministic 30 paired-certificate branches as the root baseline all pass kernel checking. Kernel time is 71.8 s versus 83.1 s, a 13.6% reduction; wall time is 80.66 s versus 100.135 s. Prefix compilation takes 94.98 s. This is insufficient to justify the 890-branch paired certificate under the 30-minute official limit. No full retry was started.

All runs used the pinned Lean/Mathlib environment, 6 GiB charged-memory cap, no swap, 4 CPU quota and TasksMax=1024. Process RSS includes shared mappings and is not the cgroup charged-memory measurement.
