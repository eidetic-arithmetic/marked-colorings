# Marked Residual Covers and Stahl's Conjecture for Four-Subsets

**Research draft — 23 December 2026.** Jason Gray; assisted by OpenAI Astra. This 42-page all-orders revision is separate from the [earlier eleven- and twelve-point snapshot](../stahl-four/README.md).

[Read the paper (PDF)](Stahl-Four.pdf) · [LaTeX source](Stahl-Four.tex) · [Recorded verification receipt](verification-receipt.json) · [Finite certificate audit (earlier core)](CERTIFICATE-AUDIT.md)

## Main claim

The manuscript presents a computer-assisted proof of Stahl's conjecture for set size four, namely

$$
\chi_{4q-r}(KG(n,4))=qn-2r,\qquad n\ge8,\quad q\ge1,\quad 0\le r<4.
$$

The earlier paper established all folds on eleven and twelve points. The new sections on [matching completions](matching.tex), [pair prices](pair-prices.tex), [repeated payments](marked-pairs.tex), and [counting before and after consuming a mark](core.tex) reduce the remaining nineteen sufficient tests to four ground sizes and then eliminate the last four. The source reports a corresponding exact affine marked-price formula, with its stated robustness restrictions.

The finite Boolean package has the same 26 canonical CNF/RUP refutations as the earlier edition. The additional exact arithmetic checks enumerate matching completions, 57 support exclusions, repeated-mark incidence margins, and the remaining profiles of the final four ground sizes. The manuscript cites classical intersecting-family and chromatic theorems; these and the written structural implications are distinct from the finite computations.

## Reproduction

Run from this directory, with Python 3 and a C++17 compiler:

```sh
python3 verify_all.py
```

This reconstructs the archived CNFs, checks reverse-unit propagation and the final empty clauses, and runs the mathematical finite checks. No SAT solver is required for replay. Optional generator scripts use PySAT; historical bounded searches are not proof evidence. The source edition's recorded run reports an empty size-four frontier. Build the paper with standard LaTeX packages:

```sh
latexmk -pdf -halt-on-error Stahl-Four.tex
```

[Counting comparison](COUNTING-COMPARISON.md) and its supplementary arithmetic Lean lemmas in [counting/](counting/) explain the earlier sufficient frontier and its cited dependencies. Those Lean lemmas do **not** establish the all-orders theorem. The new full proof is undergoing an independent adversarial audit and Lean formalization; the original 15-component finite replay has now been rerun independently; no complete formal certificate of the headline theorem or external peer review is claimed.

The PDF and original source files are reproduced exactly. Their identities are recorded in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv).

## Independent verification progress

[Independent audit, Lean package, full replay logs and remaining proof obligations](independent-audit-2026-12-23/README.md): the full original 15-component run passed; the separate kernel-proved sound LRUP checker accepted all 26 archived concrete traces (331,050 additions). The concrete one-mark Lean encoding exactly matches the archived 32,988-clause CNF, including the anchor symmetry proof. Its actual trace acceptance was executed natively, not reduced as a closed kernel proof term. Star separation, smaller-fold deletion, marked arithmetic and eight exact separating margins are formally checked; the all-orders theorem and remaining structural proof are not fully formalized. No fatal gap was identified in the reviewed written reductions. The complete proof remains a research draft.
