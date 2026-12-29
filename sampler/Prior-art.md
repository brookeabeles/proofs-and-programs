# Originality check · 29 December 2026

## Question to compare

Take the best integer allocation of M identical seeds to n labels for each given positive target p. Measure error by Kullback–Leibler divergence from the induced distribution q to p. Now maximize that optimal error over the entire simplex of targets. The candidate new results are the finite formula in Theorem 1, the reduction to one exceptional coordinate, and the exact uniform-target crossover and its asymptotic expansion in Theorem 2.

**Assessment.** I found no public source giving the same outer maximum or crossover. The fixed-target optimization, its thresholds, and the use of seed counts are established ideas. The manuscript makes no priority claim for them. The search cannot rule out unpublished work, unindexed proofs, or an equivalent result in another notation.

## Closest matches

| Source and location | What overlaps | What remains distinct in the note |
|---|---|---|
| [Böcherer and Geiger, Optimal Quantization for Distribution Synthesis](https://arxiv.org/pdf/1307.6843), Propositions 3 and 4, especially the discussion following (44) | Optimal M-type approximation in the same direction of divergence. The authors give target-dependent error bounds and discuss their lack of finite-M tightness. | Theorem 1 evaluates a supremum over all targets at fixed n and M. This is a different guarantee from a small error for one fixed target as M grows. |
| [Saad et al., Optimal Approximate Sampling from Discrete Probability Distributions](https://www.cs.cmu.edu/~fsaad/assets/papers/2020-SaadEtAl-POPL.pdf), Problem 4.6 and Theorem 4.7 | Finds an optimum with prescribed denominator and target for general f-divergences. Their larger sampler model also considers other denominators. | The inner minimization is prior art. The note uses M equally probable seeds with no reuse of bits across calls. |
| [Reznik, Quantization of Discrete Probability Distributions](https://arxiv.org/pdf/1008.3597), Sections 2–4 | Studies covering radii and the same lattice of types for norm distances. | The error here is asymmetric relative entropy. In particular, deleting a rare token has a finite cost in the chosen direction. |
| [Agnew, Optimal Congressional Apportionment](https://www.raagnew.com/uploads/5/7/1/7/57174385/apportionment.pdf) and [Charman, The Census and the Second Law](https://arxiv.org/pdf/1712.09440) | Replace seeds by seats and p by population shares. The identric-mean rule has threshold A_j/e, equivalent under a common scale. | An optimal allocation for populations is one ingredient. The worst population shares at fixed size are a separate question. |
| [Geiger and Böcherer, Greedy Algorithms for Optimal Distribution Approximation](https://doi.org/10.3390/e18070262), Section 1 and error analysis | General greedy framework with both orientations of divergence. | Results on D(p || q) must be distinguished from this objective. When M is smaller than n the former is infinite on every full-support target. |
| [Song and Shah, Sharp Nucleus Probability Bounds](https://arxiv.org/abs/2612.18824), §4.5, [text consulted](https://arxiv.cnoctave.top/pdf/2612.18824) | Sharp integer counts for a specified cumulative sampling rule with possible uncertainty in the weights. | Here the rule itself is chosen to minimize divergence. The worst case ranges over all target distributions with a given number of survivors. |
| [Forall R&D, Sampler Integrity and Determinism](https://tractable.for-all.dev/problems/sampler-verification) | Requests distributional guarantees and freedom from hidden state. | A project brief is evidence of interest. It supplies neither a formal open conjecture nor proof of priority. The package includes partial machine verification and a general written proof. |

## Search scope and how to challenge the result

I used public web search, full-text paper search and searches for the project name in public code. The following terms summarize the queries and provide a starting point for an updated search.

- “Sampler Integrity and Determinism”, “sampler-verification”, “PRISM”, “top-p”, “nucleus”, “finite-grid”, “certified sampling”
- “M-type approximation”, “distribution synthesis”, “resolvability”, “worst-case informational divergence”, “minimax”, “relative entropy”, “fixed-bit sampling”
- “type lattice”, “covering radius”, “KL”, “quantization of probability distributions”, “simplex”, “sharp bounds”
- “apportionment”, “identric mean”, “entropy”, “maximum divergence”, “worst case”, “divisor method”

A result evaluating the same maximum for all n and M would supersede Theorem 1 even with another proof. An earlier proof restricted to powers of two would cover the main implementation setting. The crossover or its expansion may also have appeared separately. A bound for each fixed p can have a different rate because the outer maximizer changes with M. For example, the least target mass along a worst-case family can tend to zero. This distinction matters when comparing the fixed-vocabulary asymptotics.

The search did not establish an open-problem history or acceptance by the catalog authors. No external referee has reviewed the note.
