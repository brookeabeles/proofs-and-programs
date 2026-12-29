#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export PYTHON="${PYTHON:-python3}"
case "${1:-quick}" in
  quick)
    "$PYTHON" demo.py
    (cd context && PYTHONPATH=Context-py "$PYTHON" test_allocator.py)
    (cd sampler && "$PYTHON" test_radius.py && PYTHONPATH=Sampler-py "$PYTHON" test_sampler.py)
    ;;
  full)
    "$PYTHON" demo.py
    bash context/reproduce.sh
    bash sampler/reproduce.sh
    "$PYTHON" checks/crosscheck.py
    ;;
  *) echo "Usage: bash verify.sh [quick|full]" >&2; exit 2 ;;
esac
