# Context allocation under adversarial length

This package implements the [Forall R&D brief](https://tractable.for-all.dev/problems/context-window-integrity) and includes an additional research note. The code uses zero-based indices. The note uses one-based indices. Higher priority comes first.

## Call the generated Python

From the `context/` directory on macOS or Linux, run the following. The allocator and its basic tests use only Python and the included Dafny runtime.

```bash
PYTHONPATH=Context-py python3 - <<'PY'
from allocator import allocate, pack
print(allocate(10, [3,2], [1,10]))                # disjoint limits (3, 7)
print(allocate(10, [3,2], [1,10], slots=False))   # retained tokens (1, 9)
print(pack(4, [2,1], [[21,22], [41,42,43]], required=1))
# ((21, 22), (41, 42))
PY
PYTHONPATH=Context-py python3 test_allocator.py
python3 coalitions.py
```

For an application, put this folder and its Context-py subfolder on the Python import path in an isolated environment. Call `allocate(budget, reservations, requests)` for the literal reservation guarantee, then slice each section to its returned limit. Choose `slots=False` to recover short earlier sections' unused space for later sections.

- Supply a trusted, fixed section order, reservations and usable budget, with every mandatory section fully funded. Valid lengths include zero. Invalid counts, mismatched lengths and reservations over budget are rejected.
- Deduct framing, fixed overhead and desired output capacity first. Use actual counts for pre-tokenized payloads. Preserve section boundaries and roles. If the final representation changes, recheck it before serving. The count proof assumes no later truncation.
- `pack` is a tested convenience adapter for pre-tokenized payloads. It checks the required leading sections have sufficient reservations and slices separate token arrays. It materializes its inputs. Use count-only allocation when handling large untrusted sources, with independent resource limits.
- A count guarantee alone cannot establish faithful parsing, absence of injection, behavioral compliance or full service security. The implementation was not integrated into a live service.

## Replay the proof

Use [Dafny 4.11.0](https://github.com/dafny-lang/dafny/releases/tag/v4.11.0) with its bundled solver. The optional independent finite-policy script uses Python 3.12 and z3-solver 4.15.4.0. These standalone commands are sufficient to check the unbounded proofs.

```bash
dafny verify --manual-lemma-induction Context.dfy
dafny verify --manual-lemma-induction Bounds.dfy
dafny audit Context.dfy Bounds.dfy
```

For a complete replay in a Python virtual environment, run

```bash
python3 -m pip install z3-solver==4.15.4.0
bash reproduce.sh
```

The script accepts DAFNY and PYTHON environment variables naming executables. It reruns both proofs, audits their assumptions, regenerates Python into a fresh temporary directory, compares the generated source and runtime byte for byte, then runs the tests. The audit command performs no verification itself. It prints a line saying so between the two verification phases. See results.txt for the actual transcript. The runtime is covered by LICENSE-Dafny.txt.

## What each check establishes

| Artifact | Scope |
| --- | --- |
| Context.dfy | Allocate proves the counts, total budget and agreement with the prefix recurrence. PrefixStable proves equality under suffix edits for two outputs. Cut and UpperBound establish the general bound. PrefixOptimal compares the retained-token output to every legal one-sided policy. |
| Bounds.dfy | Supporting results for the extension. Uncross compares nested minima, DropBound and BudgetLaw bound total positive losses assuming the minimizing sets and cap identities. Feasible and Dominates prove the generic recurrence properties. Obstruction proves the arithmetic contradiction. |
| Context-Allocation.tex and PDF | Complete written arguments. Build with XeLaTeX and the Latin Modern and Lato fonts. The proof of the extension includes steps outside Dafny, particularly the partition reduction, derivation of the caps, realization of the converse and exact waste formula. |
| allocator.py and Context-py/ | Handwritten input validation plus Dafny-generated code. Compiler, runtime and Python glue are outside the proof. |
| test_allocator.py | All 0 to 4 sections with each reservation in 0..2, surplus in 0..2 and request in 0..3. Enumerates feasible grant vectors under the derived cuts and maximizes each prefix separately. Compares all single-coordinate increases in that grid. Also covers large integers, a 10,000-section vector and rejection cases. |
| coalitions.py | Exponential reference, for small tables only. Enumerates monotone three-section budgets in 0..3 and all their distinct closures. Tests five reservation vectors and two surpluses per submodular closure. Constructs a counterexample for every other closure. |
| check_policies.py | Z3 integer variables for each action at each input. Uses only floors, requests, budget and group loss bounds as constraints. Checks three finite positive examples and separately optimizes the six prefix values in the counterexample. This check does not rely on the cut formula to restrict competing policies. |
| Search-and-scope.md | Catalog triage, related work, novelty limits and queries. |

A rerun with a different solver or Dafny release may have different verification counts. The results await independent review.
