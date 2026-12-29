#!/bin/bash
set -eo pipefail
ulimit -v 262144
for s in single multi; do timeout -s KILL 5s python3 -IB CutCertificates.py "$1" "$s" --candidate; done
for block in {0..15} sample diamond; do timeout -s KILL 5s python3 -IB AllEnds.py "$1" "$block"; done
