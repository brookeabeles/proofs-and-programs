# Verified inference

Two questions about the code around a language model. How much of a prompt can you keep while protecting higher priorities? How close can a sampler get to a target distribution with a fixed number of random bits?

[Context allocation · 5 pages](context/Context-Allocation.pdf) · [Finite-seed sampling · 6 pages](sampler/Finite-Seed-Sampling.pdf) · [Run the examples](#reproduce)

## One fair coin, two possible answers

Suppose you get one fair coin flip to simulate a biased coin. You can always say heads, always say tails, or use the flip. Which bias is hardest to approximate?

**80/20**, up to swapping the labels, when error is measured by Kullback–Leibler divergence from the output law to the target. At that point the two best strategies tie.

| Strategy | Probability of heads | Error in nats against an 80/20 target |
|---|---:|---:|
| Always say heads | 1 | 0.223144 |
| Use the flip | 1/2 | 0.223144 |
| Always say tails | 0 | 1.609438 |

For a target heads probability $p$ between $1/2$ and $1$, always saying heads costs $-\log p$. Using the flip costs $-\tfrac12\log(4p(1-p))$. The first cost decreases and the second increases. Their minimum peaks where $p^2=4p(1-p)$, at $p=4/5$.

The [sampling note](sampler/Finite-Seed-Sampling.pdf) extends this calculation to any number of labels and equally likely seeds. It gives a finite formula for the largest attainable error **after choosing the best sampler for each target** and identifies when the uniform target is hardest. [Exact arithmetic](sampler/radius.py) · [Earlier work on fixed targets](sampler/Prior-art.md)

## Why two token slots can sit empty

A high-priority section asks for all ten slots. A lower-priority section reserves two but asks for none. If the lower request grows to two, it must get both, and the first section cannot lose tokens. That forces an eight-token cap on the first section even before the request grows.

The [allocation note](context/Context-Allocation.pdf) proves that a single rule can maximize every priority prefix simultaneously under strict protection. It then asks when limited borrowing is possible. The answer depends on the **sum of individual losses**. If two sections lose one token each while a third gains one, the net loss is one but the displacement is two. [Three-token example](context/Context-Allocation.tex#L124) · [Related work](context/Search-and-scope.md)

## What has been verified?

| Claim | Evidence | Scope |
|---|---|---|
| Reservation, budget, stability and optimal prefix totals | [Context.dfy](context/Context.dfy) | Arbitrary finite sequences of nonnegative counts with feasible reservations. Optimality compares retained lengths with every legal policy. |
| Group borrowing and worst unused space | [Bounds.dfy](context/Bounds.dfy) and a written proof | Dafny checks supporting lemmas. The equivalence, including the converse with extra zero-reservation sections, and the waste formula rely on the written argument. |
| Stateless planning and exact seed intervals | [Sampler.dfy](sampler/Sampler.dfy) | The planner and draw function read no ambient heap state. A successful plan assigns every seed exactly once. Seven [PRISM models](sampler/models) check draws from computed plans. |
| Worst-case sampling error and uniform crossover | [Written proof](sampler/Finite-Seed-Sampling.tex) and [enumeration](sampler/test_radius.py) | The minimax theorem, numerical enclosure argument and retry termination remain outside the machine proof. |

These are research implementations. The allocator assumes correct token counts and framing. The sampler assumes fresh independent uniform seeds and measures error against the distribution after filtering. Neither study evaluates a deployed service.

## Reproduce

With Python 3.12 and Bash, the demo and quick tests need no additional packages.

```bash
git clone https://github.com/brookeabeles/verified-inference.git
cd verified-inference
python3 demo.py
bash verify.sh quick
```

For the full run, install [Dafny 4.11.0](https://github.com/dafny-lang/dafny/releases/tag/v4.11.0), [PRISM 4.9](https://www.prismmodelchecker.org/download.php) and Java. Put both tools on your PATH or set DAFNY and PRISM to absolute executable paths. Then run the following on Linux.

```bash
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install z3-solver==4.15.4.0
bash verify.sh full
```

The full run verifies the Dafny sources, compares freshly generated Python with the checked-in code, runs the finite tests and performs [additional exact checks](checks/crosscheck.py). See the [allocator transcript](context/results.txt), [sampler transcript](sampler/results.txt) and the individual [context](context/README.md) and [sampler](sampler/README.md) guides.

## Background and review

Brooke Abeles · December 2026. This work responds to two project sketches by Quinn Dougherty and Max von Hippel in Forall R&D's catalog, [Context Window Integrity Under Adversarial Length](https://tractable.for-all.dev/problems/context-window-integrity) and [Sampler Integrity and Determinism](https://tractable.for-all.dev/problems/sampler-verification).

Developed with substantial assistance from OpenAI Codex in the mathematical arguments, implementation, tests and writing. The notes have not been independently refereed. Corrections, counterexamples and references to earlier results are welcome, especially for the strict merge inequality in the sampling note and the three-receiver converse in the allocation note.
