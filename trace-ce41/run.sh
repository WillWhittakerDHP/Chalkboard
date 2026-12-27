#!/usr/bin/env bash
# The whole trace, from real Lean to the consumer. Not maintained and not to be landed.
#   PROJECT=<built NATIVE/LEAN of 1.0.1> LEAN_BIN=<Lean 4.36.0 bin> PY=<python with the gateway's packages> TRACE=<empty directory> trace-ce41/run.sh
set -eu
here=$(cd "$(dirname "$0")" && pwd); export PATH="$LEAN_BIN:$PATH" PYTHONDONTWRITEBYTECODE=1 TRACE
mkdir -p "$TRACE"
[ -f "$TRACE/lean/gone/resolver.json" ] || CASCADE_CONSOLIDATION_PORTABLE=1 CASCADE_FOUNDATION="$PROJECT" CASCADE_CONSOLIDATION_DATA="$TRACE/data" python3 -B "$here/facts.py"
export CHAIN_LEAN_PATH=$(ls -d "$PROJECT"/.lake/build/lib/lean "$PROJECT"/.lake/packages/*/.lake/build/lib/lean | tr '\n' ':')
"$PY" -B "$here/chain.py"
