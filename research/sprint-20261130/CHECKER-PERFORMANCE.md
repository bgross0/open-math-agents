# Official checker source preparation

On 2026-11-30 the full repository's approximately 36,600 generated source files
caused several minutes of disk-bound copying before Lean started. Four independent
checks made little progress through this preparation stage. Dependency caches
were preserved throughout.

`create_sparse_check_clone.py REPO PROOF_REL DEST` creates a new, isolated shared
Git clone, containing `tools/`, `data/`, and the submitted proof's complete recursive
OMA source import closure. It copies the candidate unchanged and verifies SHA256
hashes for every closure file, plus byte equality for the official checker, lint,
and catalogue. It does not modify the checker, catalogue, statement guard, axiom
audit, or any existing checkout's sparse configuration. Destination must not exist.
The clone borrows Git objects from its source, so retain that source repository.

The helper was reproduced on the Erdos101 pattern-capture child: seven files,
502,061 bytes, base fedf8b6d92e550c35ee75e17a5615bfaffe8c6ac. The six imported
reduction filenames have no normalized-module-name collisions in the full source
repository. Source preparation now takes seconds. The initial dependency graph
scan still took several minutes of cold disk reads before Lean compilation began.
This performance result is not a proof acceptance receipt.

Use the existing pinned `OMA_FC` checkout and put `$HOME/.elan/bin` on PATH when
calling the unmodified `tools/check.sh`. Small checks use a 6 GiB cgroup memory
cap; the large insertion certificates use 10 GiB and currently charge about
6 GiB each. Runs use four Lean threads, zero cgroup swap, and a 400% CPU quota. Disable core dumps in
the launching shell. Do not pass an additional restrictive Lean heap limit:
imported Mathlib objects can exceed it even when shared physical memory fits.

`LEAN_NUM_THREADS=4` does not cap every transient operating-system thread.
The dyadic H3 proof needed about 146 tasks and failed with `TasksMax=128` despite
having enough memory. Use the default task limit or a cap of at least 1024;
CPUQuota continues to bound CPU consumption. These were environment failures,
not proof changes. The same H3 source then passed the unmodified checker.

The root checkout temporarily used generated source directories under
`/dev/shm/oma-root-generated-20261130`. At 05:59 UTC, after the original q23 check
terminated, both generated-source symlinks were replaced with durable on-disk
directories. All 6,330 copied reduction-source hashes matched; the statements
directory was empty. Original `.disk-backup-20261130` directories were preserved.
The existing `.lake/build` and `.lake/packages` caches remain untouched. The
environment no longer depends on RAM directories surviving a reboot. See
`PERSISTENT-ENVIRONMENT.json` for pins, paths, and copy counts.

Only copy-stage runs were stopped for this measured optimization. Active Lean
compilations continue under their original official timeouts. Before submission,
refresh upstream and verify that every imported source hash still matches, then
require an accepted official verdict for the exact submitted proof hash.
