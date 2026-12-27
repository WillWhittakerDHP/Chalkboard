#!/bin/bash
# Rebuilds everything into work/. The first four files see Mathlib and this folder only.
cd "$(dirname "$0")"; S=/tmp/claude-0/s/285422884652/scratchpad
for f in Acts Lists Tools Further; do work/lm -o work/$f.olean $f.lean || exit 1; done
export EXTRA=$PWD/work
for f in Compare1 Compare2; do $S/bin/leanv -o work/$f.olean $f.lean || exit 1; done
$S/bin/reach Compare2 $(cut -d: -f1 work/reach2.txt)
