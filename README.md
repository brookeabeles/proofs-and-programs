# Proofs and Programs

Brooke Abeles · Papers, formal proofs and reproducible experiments

| Question | Main result | Paper and code |
|---|---|---|
| Can ordering constraints destroy all real roots of the averaged matching determinant? | Yes, with four vertices. Any constraints on at most three vertices preserve real roots. | [Paper, pp. 1–3](matching/Matching-Determinants.pdf) · [Lean counterexample](matching/Counterexample.lean) |
| Can the averaged matching determinant of a connected unicyclic graph be reconstructed from its vertex-deleted polynomials? | Yes. When there is a leaf and the order is even, the smallest linear coefficient recovers the missing term. | [Paper, pp. 4–5](matching/Matching-Determinants.pdf#page=4) · [Lean reduction](matching/Branch.lean) |
| If a countable topological group splits into countably many dense sets, must it admit an expansive sequence? | No, even in a countably infinite Hausdorff Boolean group. | [Kourovka 21.107](lean/Kourovka-21.107.pdf) · [Lean](lean/Kourovka21107.lean) |
| Can fractional entries improve the maximum permanent in order four? | The Klein four-group construction attains the maximum in every dimension $d \ge 3$. Every maximizer is binary. | [Order four](lean/OrderFour.pdf) · [Lean](lean/OrderFour.lean) |
| Which distributions are hardest to sample with a fixed number of random bits? | For one fair bit and two outcomes, 80/20 is hardest under Kullback–Leibler divergence from sampler to target. | [Finite-seed sampling](sampler/Finite-Seed-Sampling.pdf) · [Code](sampler/) |
| How much of a prompt can you keep while protecting higher priorities? | One allocation rule maximizes every priority prefix simultaneously under strict protection. | [Context allocation](context/Context-Allocation.pdf) · [Code](context/) |

## Mathematical proofs

**[Two questions on averaged matching determinants](matching/).** Averaging over all vertex orders preserves real roots. On two disjoint four-cycles, fixing the relative order of four vertices gives

$$
\left(x^4-4x^2+\frac{8}{5}\right)^2+\frac{16}{525},
$$

which has no real zero. Lean verifies the counterexample. The [written proof](matching/Matching-Determinants.pdf) shows that comparisons involving at most three vertices always preserve real roots. The same note recovers the unrestricted polynomial of a connected unicyclic graph from its vertex-deleted polynomials. Lean checks the reconstruction argument under [explicit graph and weight assumptions](matching/Branch.lean), which the note proves for this class.

[Reproduce the matching results](matching/#reproduction) · [Verification transcript](matching/verification.txt)

**[Kourovka Notebook 21.107](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=201).** The counterexample uses finite subsets of the natural numbers under symmetric difference. The group splits into countably many dense sets. For any sequence of pairwise disjoint finite sets, a single nonempty open neighborhood misses infinitely many terms. Lean checks both the printed and nonempty-open formulations.

**[The maximum permanent of order four](https://arxiv.org/pdf/2612.38702#page=3).** Assign nonnegative real weights to the cells of a grid with four positions along each axis. Require every line to sum to one. A diagonal uses all four symbols in each coordinate. For $d \ge 3$, the largest possible sum of products along unordered diagonals is

$$
\frac{24^{d-1} + (2+3(-1)^d) 8^{d-1}}{64}.
$$

Lean checks the upper bound, attainment, the penalty for fractional entries and the count of each unordered diagonal exactly once. The classification of maximizers and the general filter criterion in the Kourovka note have separate written proofs.

[Run the Kourovka and order-four proofs](lean/#verification) · [Check the statements](lean/Check.lean) · [Read the verification output](lean/verification.txt)

## Verified inference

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

This table covers the two inference projects. The [Kourovka and order-four guide](lean/) and the [matching guide](matching/) describe the scope of the Lean proofs.

| Claim | Evidence | Scope |
|---|---|---|
| Reservation, budget, stability and optimal prefix totals | [Context.dfy](context/Context.dfy) | Arbitrary finite sequences of nonnegative counts with feasible reservations. Optimality compares retained lengths with every legal policy. |
| Group borrowing and worst unused space | [Bounds.dfy](context/Bounds.dfy) and a written proof | Dafny checks supporting lemmas. The equivalence, including the converse with extra zero-reservation sections, and the waste formula rely on the written argument. |
| Stateless planning and exact seed intervals | [Sampler.dfy](sampler/Sampler.dfy) | The planner and draw function read no ambient heap state. A successful plan assigns every seed exactly once. Seven [PRISM models](sampler/models) check draws from computed plans. |
| Worst-case sampling error and uniform crossover | [Written proof](sampler/Finite-Seed-Sampling.tex) and [enumeration](sampler/test_radius.py) | The minimax theorem, numerical enclosure argument and retry termination remain outside the machine proof. |

These are research implementations. The allocator assumes correct token counts and framing. The sampler assumes fresh independent uniform seeds and measures error against the distribution after filtering. Neither study evaluates a deployed service.

## Reproduce

For the mathematical proofs, follow the [Kourovka and order-four instructions](lean/#verification) or the [matching instructions](matching/#reproduction). The inference demo and quick tests require only Python 3.12 and Bash.

```bash
git clone https://github.com/brookeabeles/proofs-and-programs.git
cd proofs-and-programs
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

The inference projects respond to sketches by Quinn Dougherty and Max von Hippel in Forall R&D's catalog, [Context Window Integrity Under Adversarial Length](https://tractable.for-all.dev/problems/context-window-integrity) and [Sampler Integrity and Determinism](https://tractable.for-all.dev/problems/sampler-verification).

ChatGPT generated the mathematical notes and their Lean formalizations for independent review. The inference projects were developed with substantial assistance from OpenAI Codex in the mathematical arguments, implementation, tests and writing. These papers have not been independently refereed. Corrections, counterexamples and references to earlier results are welcome, especially for the strict merge inequality in the sampling note and the three-receiver converse in the allocation note.
