#!/usr/bin/env bash
set -eu
ulimit -c 0
export PATH=/home/zlab/.elan/bin:$PATH
export LEAN_NUM_THREADS=4
export OMA_FC=/home/zlab/.local/share/oma/fc-number-theory
cd /home/zlab/GitHub/oma-number-q31-pruned
exec bash tools/check.sh proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1.H2.lean .oma/verdict-pruned.json
