# November 30 proof sprint

These are exact catalogue steps, not solutions of the full Erdős 1052 conjecture.
Three proofs passed the unmodified official local checker and were submitted under bgross0.
The smooth-cube proof also passed upstream CI run 46352613940 (artifact 15346478413).
The prime-factor-count proof passed upstream CI run 46352870626 (artifact 15347032749).
All inspected axiom audits report only propext, Classical.choice, and Quot.sound.
No merge or point credit is claimed by this record. See SUBMISSIONS.json for targets and PRs.

The bounded-prime-support proof adapts accepted finiteness lemmas by adammcarter and muhuuh;
the source file credits both. It converts finiteness at each exact prime-factor count into
a uniform bound for counts at most k. The local checker took 110.4 seconds inside a 6 GiB
cgroup with swap disabled and four Lean threads; cgroup peak was 1.5 GiB.

Pins: formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Lean 4.33.1;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Persistent dependency caches are
under ~/.local/share/oma and were preserved.

A344620 research is on research/a344620-kernel-20261129. Its parent PR119934 remains
pending; the finite H1 candidate has not been submitted.

## Scoring correction

The prior 2/2/3-point estimates are withdrawn. The common ancestor
Erdos1052.erdos_1052.R2.H1.R4 was merged after three other reductions of its target
were already registered. The scoring system caps registration at three reductions
per target (lib/ledgercore.ts and oma_register_reduction); the proof credit path
requires a registered step. These exact proofs remain kernel-valid and submitted,
but currently cannot earn points through the existing scoring paths.
The file-backed problem API fallback is not evidence of scoring eligibility.
Future points work must check actual registration before proof development.
