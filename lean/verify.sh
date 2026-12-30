#!/bin/sh
# Run in this directory with lake env sh verify.sh.
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for module in Kourovka21107 OrderFour; do
    lean --trust=0 -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
done
lean --trust=0 -DwarningAsError=true Check.lean
