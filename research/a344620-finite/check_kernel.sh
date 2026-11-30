#!/usr/bin/env bash
# Standalone research check, not the official catalogue submission checker.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
source "$HERE/env.sh"
bash "$HERE/check_environment.sh"
mode="${1:-benchmark}"
case "$mode" in
  bitset) exec python3 "$HERE/check_bitset.py" ;;
  benchmark)
    python3 "$HERE/generate_kernel.py" --benchmark --output "$HERE/BenchmarkA344620.lean"
    source_file="$HERE/BenchmarkA344620.lean" ;;
  full)
    python3 "$HERE/generate_lean.py"
    python3 "$HERE/generate_kernel.py"
    source_file="$HERE/KernelA344620.lean" ;;
  *) printf 'Usage: %s [benchmark|full|bitset]\n' "$0" >&2; exit 2 ;;
esac
audit_file="$(mktemp "$OMA_FC/A344620AuditXXXXXX.lean")"
trap 'rm -f "$audit_file"' EXIT
cat "$source_file" > "$audit_file"
if [ "$mode" = full ]; then
  printf '\n#print axioms A344620Finite.finite_jacobi\n' >> "$audit_file"
fi
ulimit -c 0
cd "$OMA_FC"
/usr/bin/time -v timeout --kill-after=10s 1800 lake env lean -j 4 -M 6000 "$audit_file"
