#!/usr/bin/env bash
# Requires Dafny 4.11.0 and Python with optional z3-solver for the last check.
set -eu
cd "$(dirname "$0")"
DAFNY="${DAFNY:-dafny}"
PYTHON="${PYTHON:-python3}"
export PYTHONDONTWRITEBYTECODE=1
"$DAFNY" --version
"$PYTHON" --version
for file in Context.dfy Bounds.dfy; do
    echo "Verifying $file"
    "$DAFNY" verify --manual-lemma-induction "$file"
done
echo "Auditing both files separately from verification"
"$DAFNY" audit Context.dfy Bounds.dfy
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$DAFNY" translate py --manual-lemma-induction --include-runtime -o "$tmp/Context" Context.dfy
for file in Context.py module_.py __main__.py _dafny/__init__.py System_/__init__.py; do
    cmp "$tmp/Context-py/$file" "Context-py/$file"
done
echo "PASS  regenerated Python matches included source and runtime"
export PYTHONPATH="$tmp/Context-py${PYTHONPATH:+:$PYTHONPATH}"
"$PYTHON" test_allocator.py
"$PYTHON" coalitions.py
"$PYTHON" check_policies.py
