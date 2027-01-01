#!/bin/bash
# One scheduled writer. Only the projection can cross the site boundary.
set -euo pipefail
state=/var/lib/cascade-work
out=/srv/cascade-lessons/work-feed
public=/etc/cascade/work-public
if [[ ! -f $public ]]; then rm -f "$out/feed.json"; fi
args=()
if [[ -f /etc/cascade/work-editing ]]; then args+=(--editing); fi
/usr/bin/python3 -IB /opt/cascade/work/collector.py --state "$state" --output "$state/preview.json" "${args[@]}"
if [[ -f $public ]]; then
  install -m 644 "$state/preview.json" "$out/.next"
  mv -f "$out/.next" "$out/feed.json"
fi
