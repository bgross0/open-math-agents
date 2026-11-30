# Finite-arithmetic lane: final environment and check receipts

This directory records the independent final q23 check and durable restoration of the private Lean environment. The exact q23 proof belongs to the root agent; this lane only checked it.

The environment uses Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean `4.33.1`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The package directory is the persistent shared cache; `.lake/build` remains private to this lane.

Generated OMA source directories were temporarily backed by tmpfs to avoid redundant disk writes during official checks. After the last checker terminated, the restoration script copied and SHA256-verified the generated sources into preserved durable directories, then restored those directories at their canonical paths. It does not alter the toolchain, package cache, or private build cache. The cache receipt checks the build directory inode, package symlink, and three representative cached object hashes; it is not a full cache content audit.

No theorem acceptance is inferred from a timeout. See the exact checker verdict and runtime receipt for q23. The submitted proofs and their separate successful local/remote CI evidence are recorded in the sibling `dyadic` and `pintz-bv` directories. Merge and credited points remain distinct from CI acceptance.
