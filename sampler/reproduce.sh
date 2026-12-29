#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
DAFNY="${DAFNY:-dafny}"
PYTHON="${PYTHON:-python3}"
export PRISM="${PRISM:-prism}"
"$PYTHON" --version
"$DAFNY" --version
"$DAFNY" verify --manual-lemma-induction Sampler.dfy
echo "Separate source audit"
"$DAFNY" audit Sampler.dfy
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$DAFNY" translate py --include-runtime --manual-lemma-induction -o "$tmp/Sampler" Sampler.dfy
for src in Sampler.py module_.py __main__.py _dafny/__init__.py System_/__init__.py; do
    cmp "$tmp/Sampler-py/$src" "Sampler-py/$src"
done
echo "PASS generated Python matches bundled source and runtime"
export PYTHONPATH="$tmp/Sampler-py"
"$PYTHON" test_radius.py
"$PYTHON" transition.py
"$PYTHON" radius.py
"$PYTHON" test_sampler.py
"$PYTHON" prism_check.py
