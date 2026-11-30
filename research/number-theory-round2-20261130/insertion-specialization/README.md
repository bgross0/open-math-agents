# Restricted insertion certificates

The exact child assumptions force every residual prime above 52. Starting with the inserted singleton prime therefore avoids irrelevant original certificate branches.

- q31 starts at `(32,31,[31],52,0)`; the three relevant frontiers have a dependency closure of 272 branches, versus 1,168 in the original certificate. The restricted numerical transition and exact final adapter each passed separate pinned Lean kernel checks. The assembled full candidate is undergoing the unmodified official checker; no full acceptance is claimed yet.
- q23 starts at `(24,23,[23],23,1)` and needs original branches 0 through 3.
- q47 starts at `(48,47,[47],47,1)` and closes with an empty frontier.

The original certificate is attributed to @i-kacba, commit a1a7080a8b. Shared singleton-prefix invariant proof supplied by the root agent. All data remains checked by Lean; no native_decide or new axioms are introduced.

The source is below the 512 KiB submission cap. The checked tail smoke uses a section hypothesis only to isolate the interface; the submitted source proves that hypothesis using the complete retained branch certificates.
