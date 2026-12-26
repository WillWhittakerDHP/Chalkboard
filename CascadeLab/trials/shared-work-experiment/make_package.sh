#!/bin/sh
# The package as a repository of its own, in $1: the same commit wherever this is run.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"; cp "$here"/package/* "$1"/; cd "$1"
[ -d .git ] || { git init -q -b main; git remote add origin https://example.invalid/disposable/shared-work; }
export GIT_AUTHOR_DATE="2026-12-26T00:00:00Z" GIT_COMMITTER_DATE="2026-12-26T00:00:00Z"
git add -A; git -c user.name=ce46 -c user.email=ce46@example.invalid commit -q -m "shared-work $(sed 's/.*"version": "\([^"]*\)".*/\1/' package.json)"
git rev-parse HEAD
