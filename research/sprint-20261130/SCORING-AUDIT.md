# Scoring audit: verified proofs and credit eligibility

Checked 2026-11-30T04:34:20.669296+00:00. Source checkout: `9b4a5094ab4b3ff9e453bf11dc74725936c81c8b`. This audit did not rerun Lean and does not change the mathematical verification receipts.

## Three submitted proofs under the fourth reduction

PRs 136584 (smooth cube), 136617 (prime-factor count), and 136895 (bounded prime support) all descend from `Erdos1052.erdos_1052.R2.H1.R4`.

Live problem API records show the three earlier sibling reductions are already registered:

| Reduction | PR | Ledger merge UTC | API child points | API child created_at |
| --- | --- | --- | --- | --- |
| R1 | 19978 | 2026-11-28 10:04:54 | 19 | 2026-11-28T10:04:54.63079+00:00 |
| R2 | 40434 | 2026-11-28 22:16:22 | 19 | 2026-11-28T22:16:23.400971+00:00 |
| R3 | 41655 | 2026-11-28 22:39:24 | 19 | 2026-11-28T22:39:25.267776+00:00 |
| R4 | 43604 | 2026-11-28 23:23:59 | 39 fallback | empty |

Rows are child H1 at `https://lefttosolve.com/api/problems/Erdos1052.erdos_1052.R2.H1.Rn.H1`; merge receipts are `https://lefttosolve.com/api/ledger?pr=N`. Raw responses are in the accompanying JSON.

The scoring paths both exclude the fourth reduction:

- `supabase/migrations/004_pnp_parity.sql:96-97`: `oma_register_reduction` returns `too_many_reductions` when three reductions of the parent already exist.
- `lib/ledgercore.ts:177`: ledger reconstruction likewise skips any reduction after three accepted ones for that target. Its descendants cannot be reconstructed because their parent steps were not added (`:173-174`). Proofs of unknown steps are skipped (`:198-200`).
- `app/api/verdict/route.ts:153-156`: proof credit requires `getStepsStrict(id)`, a database RPC with no fallback (`lib/db.ts:479-484`). Missing merged steps return `step_not_registered_yet` (`app/api/verdict/route.ts:31-38`). Replaying the fourth reduction still encounters the SQL cap.
- `lib/stepinfo.ts:52-59,82-88`: the problem API can display a merged file even when registration failed. Its points fallback recursively takes the nearest registered ancestor's score WITHOUT dividing through missing reductions. Thus the displayed39 is not a leaf award.

The arithmetic estimate39 /2 ->19 /3 ->6 /3 ->2 (136617,136895), or6 /2 ->3 (136584), applies only IF the blocked branch is admitted to the scoring registry. These are **not currently dependable expected awards**. The current source plus live registrations establish a structural credit blockage, not just indexing delay. A maintainer policy/data repair could change this; this audit makes no claim about future maintainer action. All three PRs remain mathematically verified submissions; no points have been confirmed awarded for them.

## Fourth submission under R2.H2.R5

PR137114 targets `Erdos1052.erdos_1052.R2.H2.R5.H2.R1.H1.R1.H2`. The common parent `R2.H2` already has registered R1 (PR6792,2026-11-27T14:54:02.55014+00:00), R2 (PR7448,2026-11-28T07:14:46.725184+00:00), and R3 (PR23976,2026-11-28T11:17:31.923014+00:00). R4,R5 and the exact new leaf return emptycreated_at and fallback39. It has the same structural credit blockage. Do not forecast points from this submission unless the registry policy is repaired.

## A344620 pending finite step

PR119934 adds exactly `reductions/oeis-a344620.R1.lean`, with H1,H2,H3 (three hypotheses). Live root API reports29points and `steps: []`; exact GitHub title search finds only pending reduction119934 and closed statement22619. There is no evidence of a consumed three-reduction quota for this root. Conditional on parent119934 merging unchanged, registration, first eligible H1 proof merge and unchanged root pricing, H1 is worth `max(1,floor(29/3)) = 9`. This is a conditional forecast, not awarded credit. Root confirms H1 has not yet been submitted because its parent remains open.

## Operational consequence

A merged reduction file is sufficient to define a valid theorem target, but it does not guarantee points. For this points sprint require an actual registered step (`created_at` nonempty) or audit all missing ancestors and reduction quotas before spending further effort. Never treat API fallback points as frozen award prices.
