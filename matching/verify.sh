#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for name in Extensions Counts Blocks Counterexample Deck Peel Branch Check; do
  echo "Checking $name.lean"
  lean -s 8192 --trust=0 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
python3 verify_four.py
python3 verify_deck.py
