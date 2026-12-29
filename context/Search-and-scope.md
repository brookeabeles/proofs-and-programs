# Related work on context allocation

Search date 29 December 2026. [Project brief](https://tractable.for-all.dev/problems/context-window-integrity) · [Catalog](https://tractable.for-all.dev/problems)

I searched public web indexes, the arXiv literature index and GitHub. Representative queries and equivalent terms included

- “Context Window Integrity Under Adversarial Length”, “context-window-integrity”, “context allocator Dafny”, “token budget Dafny”, “priority reservation” with Lean and Frama-C, “verified prompt truncation”, “context assembly” with policy preservation or noninterference.
- “priority rule” with claims, baseline rationing, minimum guarantees, work conservation, nested booking limits, bandwidth reservation and preemption.
- Group loss bounds, submodular recourse, polymatroid sensitivity, cross-monotonic cost sharing, coalition externalities, greedy prefix optimality and capacity reservation.

A search can miss unindexed code, terminology in another field, private work or recent changes.

## Closest matches and claim boundaries

| Work | Overlap and distinction |
| --- | --- |
| [Microsoft prompt-tsx](https://github.com/microsoft/vscode-prompt-tsx) | Its documented flexReserve example already protects a later allocation and passes unused earlier budget forward. This is close prior art for the algorithm. I found no matching policy-wide optimality proof in that documentation. |
| [Ghost in the Context](https://arxiv.org/abs/2605.12535) | Protected placement and preflight under pressure. Its policy-carriage question includes substantive guarantees about meaning and binding beyond token counts. |
| [Khan's token budget proofs](https://github.com/sajjadanwar0/token-budgets-formals) | Existing mechanization includes a Dafny model of budget operations. Spending caps and cumulative priority optimality are distinct contracts. |
| [Lean Verified Tokenizers](https://srush.github.io/verified-tokenizer/) | Verified rendering, byte recovery and extension properties under stated validity conditions. This is a different layer from deciding which sections to truncate under fixed capacity. |
| [ContextPipe](https://www.vldb.org/2026/Workshops/VLDB-Workshops-2026/DATAI-ADS/ADS26_12.pdf) | Ordered, budgeted assembly with cache and compaction decisions. Its objective differs from pointwise priority dominance. |
| [Baseline Rationing](https://www.economics.ku.dk/research/publications/wp/dp_2010/1016.pdf) and [priority games](https://doi.org/10.1007/s00186-024-00876-x) | Earlier frameworks for claims, entitlement and priority. The current question couples outcomes at distinct demand vectors, and may force idle capacity. |
| [Federgruen and Groenevelt](https://business.columbia.edu/sites/default/files-efs/pubfiles/4071/federgruen_greedy_procedure.pdf) | Classical greedy optimality on constrained resource sets. Once our caps have been derived, optimization under nested caps is elementary. |
| [Bach, Proposition B.4](https://www.di.ens.fr/~fbach/submodular_fot.pdf) | The capped submodular function used in the note is a known construction, with exactly the displayed subset minimization. No originality claim for it. |
| [Harks, Klimm and Peis](https://arxiv.org/abs/1611.05372) | Sensitivity and maximality results under changes to polymatroid optimization parameters. Their bound concerns distance to a new optimizer. Here an exogenous group-specific positive-loss limit constrains a single policy across all requests. |

**Assessment.** The strict project is a verified implementation with an elementary strengthening. The best candidate for original mathematical work is the universal characterization in Theorem 2. The critical assumption is the availability of extra zero-reservation sections in arbitrary orders. Without that quantifier this note makes no necessity claim for a particular fixed order. The full equivalence remains a candidate for external review.
