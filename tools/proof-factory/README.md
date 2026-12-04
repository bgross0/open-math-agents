# Proof Factory — v0.1

Local tactic-first proof acceleration for Left to Solve. No dependencies beyond Python 3 and a prepared official OMA clone. This package is research tooling, not a proof submission. Put it in the consolidated research repository, not in an upstream proof PR.

## Deployment

1. On zlab, inspect the current official rules at https://lefttosolve.com/join.txt and the trusted upstream `tools/oma.sh` and `tools/fleet.sh`. Reconcile existing agents and leases before launching more. GitHub email privacy should be enabled. Publishing accepted proofs uses the owner's account and Apache 2.0; model usage is the owner's budget.
2. Run `python3 -m unittest -v` in this directory. These tests mock the verifier; they do not certify Lean.
3. In a separate prepared OMA clone, inspect the rejection queue and address existing rejected PRs. Use the official client to get one known/warmup target; inspect the brief, source, and duplicate status as required by the rules. Verify that the lease is yours and live. Do not use the fast pass for already-solved, pending, ambiguous or team targets without coordination.
4. `python3 /absolute/path/proof-factory/fastpass.py '<returned-id>' --repo /absolute/path/oma-clone`
5. On exit 0, inspect the file and official checker verdict, recheck if needed, and use `tools/oma.sh submit <id>` (batch mode). On exit 1, original skeleton is restored; proceed with a time-boxed agent proof or record notes and release. On exit 2, inspect the error; do not auto-submit. The helper never claims or submits a problem. It accepts only simple skeletons with one terminal sorry.
6. Repeat on 10 eligible targets, measure actual check pass rate, wall time, and source fidelity. Only then scale to multiple separate clones. Start with 4 total active workers across existing infrastructure; keep total live leases at or below 10 for the account, including deep research. Use official fleet launcher only after inspecting its options and checking current active agents. Stagger network activity across nodes; obey desk pacing, 429 and 5xx backoff, and batch submissions. Do not bypass the desk or multiply accounts to evade limits.

## Suggested first experiment

Use a fast deterministic portfolio before expensive model calls. If it fails, start a fresh short-context agent for an eligible known result or carefully selected open result; budget 5–10 minutes as an initial heuristic, not a reason to rush statement verification. Retain actual successful files, checker logs, source citations and proof hashes centrally. Keep existing Erdős 723 research separate and preserve its leases. Treat accepted known results, pending open solutions, confirmed open solutions, reductions and statement mismatches as distinct outcomes.

Record `problem_id`, source, kind, statement/source verification, local check result, actual stage durations, model/token consumption if available, submission PR, merge verdict, awarded points, and any notes. Optimize verified accepted results per model token and elapsed minute, not merely submissions. No claims of solved open problems before statement review. Use a fresh checkout/worktree per worker; do not race shared `.oma/verdict.json` or batch state.

## Limitations

The Python helper has been tested with mocked verifier outcomes only. Lean and GitHub CLI were unavailable in the authoring environment. Actual tactic parsing, `oma.sh check` success semantics, pinned toolchain, lease storage and live integrations must be validated on zlab. The timeout applies to each of three groups, not the whole proof process; if an expensive first tactic consumes the budget the rest of that group may not run. A hard process kill can leave a candidate file; inspect it before reuse. No account-wide distributed lease/pacing coordinator or automated model fallback is implemented yet. The official fleet script remains responsible for full lifecycle; ensure its workers follow the documented global limits.
