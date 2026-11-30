#!/usr/bin/env bash
# Read-only validation; never resets an existing dependency checkout.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/env.sh"
test "$(git -C "$OMA_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(cat "$OMA_FC/lean-toolchain")" = leanprover/lean4:v4.33.1
test "$(git -C "$OMA_FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$OMA_FC"
lake env lean --version
printf 'Pinned formal-conjectures and Mathlib revisions match.\n'
