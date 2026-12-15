# Marked colorings

Research papers and their Lean formalizations on the structures realized by optimal graph colorings.

## Paper I — Superexponential denominators of fractional chromatic numbers

Nick Etz and Jason Gray.

[Read the paper (PDF)](papers/01-fractional-chromatic-denominators/Superexponential-Denominators-of-Fractional-Chromatic-Numbers.pdf) · [LaTeX source](papers/01-fractional-chromatic-denominators/paper.tex) · [Formalization guide](formal/README.md) · [Proof audit](papers/01-fractional-chromatic-denominators/PROOF-AUDIT.md)

For the largest reduced denominator $\mathrm{sd}(N)$ of the fractional chromatic number of an $N$-vertex graph, we prove

$$
\log \mathrm{sd}(N)=\Theta(N\log N).
$$

The smallest positive change of fractional chromatic number under addition of one edge is $\exp(-\Theta(N\log N))$. The constructions can start with fractional chromatic number 6 and keep maximum degree at most 17 after the edge is added. More precisely, for $N\ge3030$ $\mathrm{sd}(N)\ge4r^r$, where $r$ is the largest power of two with $1908r+1122\le N$. For $N\ge15990$ the degree-bounded version uses the largest power of two with $10152r+5838\le N$. The classical upper bound is $N^{N/2}$.

The common construction encodes Boolean circuits with prescribed wire frequencies as optimal fractional colorings. As a second application, every nonempty rational polytope in the unit cube is a marked-event projection of the optimal face of a single graph with fractional chromatic number 6 and maximum degree at most 17. Integral optimal colorings project onto exactly the lattice points in each positive integral dilation. The representation has polynomial size.

## Main formal statements

| Paper | Lean declaration |
| --- | --- |
| A — denominators and one-edge changes | [`FracDenom.theorem_A`](formal/FracDenom/Paper.lean) |
| A′ — exact forcing | [`FracDenom.theorem_A'`](formal/FracDenom/Paper.lean) |
| B — circuit realization | [`FracDenom.theorem_B`](formal/FracDenom/Paper.lean) |
| C — polytope realization and integral dilations | [`FracDenom.theorem_C`](formal/FracDenom/Paper.lean) |

The main theorems are formalized in Lean 4.36.0 with Mathlib v4.36.0. The [axiom audit](formal/AXIOM-AUDIT.txt) records only propositional extensionality, classical choice and quotient soundness. The proof audit distinguishes the written illustrations and literature citations from the Lean declarations.

## Reproduce

Install [elan](https://github.com/leanprover/elan). From the repository root, check file integrity and the exact rational certificate for the 30-vertex example, build the library, and compare the printed axiom dependencies with the recorded audit.

```sh
bash scripts/verify.sh
```

The script keeps separate logs for the integrity check, exact certificate,
toolchain versions, Mathlib cache download, Lean build and axiom audit. It prints
the log directory and preserves it even if a command fails. Set `VERIFY_LOG_DIR`
to choose a directory. The CI workflows retain these logs as artifacts whenever
a runner reaches the verification steps. To run just the integrity and exact
certificate checks without installing Lean, use `bash scripts/verify.sh --checks-only`.
That option does not perform the Lean build or axiom audit.

For the Lean build alone:

```sh
cd formal
lake exe cache get
lake build
lake env lean Audit.lean
```

Build the manuscript with a TeX distribution providing the AMS packages, Latin Modern, TikZ and latexmk.

```sh
cd papers/01-fractional-chromatic-denominators
latexmk -pdf -halt-on-error paper.tex
```

## Scope and credits

Paper I constitutes the first publication in this repository. Subsequent papers will treat optimal multicoloring, extension costs and promise-coloring inference as their proofs and formalizations are completed.

Research directed by Nick Etz and Jason Gray. Mathematical investigation, proofs, formal verification, and manuscript drafted by Astra (OpenAI) and Claude (Anthropic).

The Lean formalization, code and certificate data are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) and its figures are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
