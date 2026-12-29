#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
sha256sum -c --quiet inputs.sha256
python3 -B prepare_remedy.py
for tree in baseline remedy; do
    if [ "$tree" = remedy ]; then export E21_REMEDY=1; else export E21_REMEDY=0; fi
    python3 -B run.py > "$tree/results.txt"
    python3 -B extra_checks.py > "$tree/controls.txt"
    cat "$tree/results.txt" "$tree/controls.txt"
done
python3 -B verify.py > verification.txt
cat verification.txt
