# Superexponential denominators of fractional chromatic numbers — Paper I revision

**Research draft, December 23, 2026.** Nick Etz and Jason Gray.

[Read the revised manuscript (165-page PDF)](papers/01-fractional-chromatic-denominators/Superexponential-Denominators-of-Fractional-Chromatic-Numbers.pdf) · [LaTeX source](papers/01-fractional-chromatic-denominators/paper.tex) · [Changes](CHANGES.md) · [File checksums](SHA256SUMS)

This draft extends the earlier public edition through Theorem AN. It includes:

- Theorem U: the threshold from linear to exponential fractional chromatic denominators at treewidth three, on 2-connected planar graphs of maximum degree at most nine. The exact integral palette sizes are specified at every positive fold.
- Theorem AE: for connected bounded-degree graphs, the full $N\log N$ logarithmic denominator scale persists as girth grows logarithmically in $N$; a single edge raises the fractional chromatic number by at most $1/q$. The maximum-degree bound is 90,899 and the girth bound is $\lfloor\log_{90898^4}N\rfloor$. This is **not** a claim of a logarithmic-girth planar subcubic construction.
- Theorem AF: a corresponding logarithmic-girth construction with the first change in the integral palette price at exactly fold $q$.
- Theorems AD–AN and U–AC give further constructions and classifications; see the manuscript for precise hypotheses.

## Verification and scope

The PDF, complete manuscript sources, finite certificate experiment, 1,981-module Lean import closure, audit receipt, pinned toolchain and verification scripts are the exact staged-edition artifacts. All included staged-edition file contents were checked against their recorded SHA-256 values before synchronization. The staged edition reported its manifest and cheap verification checks passed. The prior full standalone Lean replay ended at Theorem AH; no fresh full replay of the entire 1,981-module edition through AN was recorded at this draft's preparation. The newer results are therefore presented as research-draft mathematical claims, not as having a fresh full kernel replay or independent review.

The accompanying [proof audit](papers/01-fractional-chromatic-denominators/PROOF-AUDIT.md) retains the edition's original declaration references, and the [expanded Lean library](formal/README.md) contains the full import closure used by this edition. The repository's earlier public release and its older formal library remain unchanged, and this draft does not supersede them or create a new release tag. Coauthor review and additional literature comparisons remain outstanding.

From this draft folder, run the manifest, exact finite certificate, proof-map and recorded axiom-receipt checks without starting Lean:

```sh
bash scripts/verify.sh --checks-only
```

For a fresh full build and kernel replay, after installing the pinned Lean toolchain and Mathlib, run:

```sh
bash scripts/verify.sh
```

The package includes the verifier but this synchronization did not execute the full replay. The workflow file in the nested directory is retained for standalone use; it is not a repository-root workflow.

Compile the LaTeX source in that folder with a standard TeX Live distribution and repeated pdflatex passes, as required for cross-references. The source and manuscript are distributed under the repository's existing manuscript license, CC BY 4.0; code and experiments retain the existing MIT license. See [LICENSE](LICENSE).
