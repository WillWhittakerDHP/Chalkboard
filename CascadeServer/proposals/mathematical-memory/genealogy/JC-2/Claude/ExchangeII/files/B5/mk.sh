#!/bin/bash
# build the given modules in order; prints errors and other messages without lint warnings
S=/tmp/claude-0/s/285422884652/scratchpad; cd $S/lines/B5
for f in "$@"; do echo "== $f"; s=$SECONDS; EXTRA=$PWD/ov $S/bin/leanv -o ov/$f.olean $f.lean > ov/$f.log 2>&1; awk '/^[A-Za-z0-9_\/]*\.lean:[0-9]+:[0-9]+:/{p=!/ warning:/} p' ov/$f.log | head -c 9000; echo "$((SECONDS-s))s, $(grep -c ' warning:' ov/$f.log) warnings"; done
