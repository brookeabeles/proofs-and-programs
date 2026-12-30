# Two proofs in Lean

Both main statements were checked in Lean 4.24.0 with Mathlib v4.24.0 on 30 December 2026. ChatGPT generated the arguments and formalizations for Brooke Abeles. Independent mathematical review and priority are still open.

## Kourovka Notebook 21.107

There exists a countably infinite Hausdorff Boolean group that has a partition into countably many dense sets and admits no expansive sequence.

[Note](Kourovka-21.107.pdf) · [LaTeX](Kourovka-21.107.tex) · [Lean](Kourovka21107.lean) · [Problem, p. 201](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=201)

The printed definition includes every open set, hence also the empty set. The proof rules out a sequence even for nonempty open sets alone. Both definitions use a threshold that depends on the open set and the strict inequality `n > m`. The theorem `Kourovka21107.problem_21_107_both` supplies the same group and partition for both readings. `Kourovka21107.negative_answer` refutes both universal assertions for topological groups. The criterion for general filters on page 2 has a separate written proof.

## The maximum permanent in order four

For every dimension $d \ge 3$ the maximum over all nonnegative real arrays whose lines sum to one is

$$\frac{24^{d-1}+(2+3(-1)^d)8^{d-1}}{64}.$$

[Note](OrderFour.pdf) · [LaTeX](OrderFour.tex) · [Lean](OrderFour.lean) · [Question, p. 3](https://arxiv.org/pdf/2612.38702#page=3) · [Earlier binary conjecture, p. 6](https://arxiv.org/pdf/1612.01797#page=6)

`OrderFour.taranenko_maximum` proves the upper bound, attainment and necessity of binary entries. `taranenko_stability` bounds the loss at fractional entries. `grid_bijective` and `coord_vary` identify the grid and its coordinate lines. `poly_iff` derives the redundant entry cap. `perm_eq_permanent` proves equality with the sum over unordered four-element sets. The classification of maximizers in Theorem 2 has a separate written proof.

## Verification

With [elan](https://github.com/leanprover/elan) installed, run these commands from this directory.

```sh
lake update
lake exe cache get
lake env sh verify.sh
```

[Check.lean](Check.lean) imports both modules, restates the endpoints with expanded definitions and prints the axiom dependencies. See the [verification transcript](verification.txt). The build treats warnings as errors and uses trust level zero. The main theorems use only `propext`, `Classical.choice` and `Quot.sound`. Each paper can be rebuilt with two runs of pdfLaTeX on its source.
