# The exact cost of a finite random seed

Read [the proof](Finite-Seed-Sampling.pdf) for the precise statement, extremizers, threshold and limits. [Prior-art.md](Prior-art.md) documents the originality check. The [project brief](https://tractable.for-all.dev/problems/sampler-verification) is a proposal. This package is a research reference with a mathematical solution to the stated finite-seed problem and selected machine-checked guarantees.

## Try the sampler

From the repository root, run the following commands in a Bash shell. The generated Python and its runtime are included. Only the Python standard library is needed for these examples. The tested version was Python 3.12.

```bash
cd sampler
PYTHONPATH=Sampler-py python3 - <<'PY'
from stateless import plan, sample, draw
from radius import exact, radius
scores = (2, 1, 0, -1)
tickets, precision = plan(scores, bits=4)
print(tickets, precision)                    # (10, 4, 1, 1) 24
print(sample(scores, 10, bits=4))            # 1
print([draw(tickets, u) for u in range(16)])
print(exact(2, 2))                           # (Fraction(25, 16), 1)
print(radius(50, 65536)[0])                  # about 0.00027505635 nats
PY
```

`plan` divides each logit by the positive temperature. It ranks by decreasing score, breaking ties by increasing token index. It keeps the top k and then the shortest prefix covering at least top_p of their mass. Defaults use temperature 1 and retain all tokens. Inputs are tuples of integers, finite Python floats or fractions.Fraction values. Floats denote their exact binary values. The returned counts follow the original token order. The second return value reports the working precision on the successful attempt.

Provide a fresh, independent uniform integer in [0, 2**bits) for every draw. A specific seed always gives a deterministic token. No generator or global random state is used here. The error compares the output law to the normalized target after filtering, in the direction D(output || target). Some positive target probabilities can map to zero. Reusing a seed or choosing seeds adversarially voids the distributional guarantee. Variable-time arithmetic and quadratic ranking make this a correctness reference for small examples.

`radius(n,m)` gives the numerical worst error in nats and one maximizing index. Here m is the number of equally probable seeds, so set m = 2**bits. The numerical method uses high precision without interval certification. `exact(n,m)` returns exp(m times the worst error) as a rational and one index. Use it for small m because its integers grow rapidly.

## Reproduce the checks

From the sampler directory, run these without Python optimization flags.

```bash
python3 test_radius.py
python3 transition.py
python3 radius.py
PYTHONPATH=Sampler-py python3 test_sampler.py
```

For a full run, install [Dafny 4.11.0](https://github.com/dafny-lang/dafny/releases/tag/v4.11.0) and [PRISM 4.9](https://www.prismmodelchecker.org/download.php) with a working Java installation. The run used Linux on x86-64. With both executables on PATH, run `bash reproduce.sh`. Alternatively set DAFNY and PRISM to absolute executable paths and PYTHON to the desired Python binary. The script translates Dafny into a temporary directory, compares the source and runtime with the bundled Python, executes the tests, regenerates the models in models/ and runs the exact model checker. [results.txt](results.txt) contains the recorded output. The separate source audit produces an informational line about skipping verification. The verify and translate commands each run the verifier.

## Which claims were checked?

- **Written proof.** The six-page note proves the finite formula, the uniform transition and its expansion, the interval logic, the greedy rule and eventual resolution of every comparison in exact arithmetic. Its source is included. To typeset, use XeLaTeX twice with Latin Modern and Lato available.
- **Dafny.** See Sampler.dfy, particularly NoAmbientReads and PlannedLaw. The planner and draw function have empty heap read sets. For any successful plan its nonnegative counts sum to the seed count and the draw function maps exactly the specified interval of seeds to each token. This proof allows an unsuccessful finite precision attempt. The written termination argument covers the retry loop in stateless.py. The compiler, runtime, Python wrapper and random source remain trusted. The Dafny runtime license is included.
- **PRISM.** prism_check.py constructs seven discrete-time Markov chains starting from the computed plans. It compares the exact termination and output probabilities with the expected fractions and direct execution on every seed. The models do not calculate the plan from the logits.
- **Enumeration.** test_radius.py checks all corners up to permutations for 220 parameter pairs and performs a separate exhaustive output-law comparison on small example targets. transition.py checks thresholds by integer arithmetic and separately prints floating estimates. test_sampler.py compares small cases with high-precision calculations, including tied scores, and checks larger bit budgets.
- **Limits.** The mathematical results have not been formally checked end to end or independently refereed. No production inference server was evaluated.
