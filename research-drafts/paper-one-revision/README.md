# Superexponential denominators of fractional chromatic numbers — Paper I revision

**Research draft, December 23, 2026.** Nick Etz and Jason Gray.

[Read the revised manuscript (165-page PDF)](papers/01-fractional-chromatic-denominators/Superexponential-Denominators-of-Fractional-Chromatic-Numbers.pdf) · [LaTeX source](papers/01-fractional-chromatic-denominators/paper.tex) · [Changes](CHANGES.md) · [File checksums](SHA256SUMS)

This draft extends the earlier public edition through Theorem AN. It includes:

- Theorem U: the threshold from linear to exponential fractional chromatic denominators at treewidth three, on 2-connected planar graphs of maximum degree at most nine. The exact integral palette sizes are specified at every positive fold.
- Theorem AE: for connected bounded-degree graphs, the full $N\log N$ logarithmic denominator scale persists as girth grows logarithmically in $N$; a single edge raises the fractional chromatic number by at most $1/q$. The maximum-degree bound is 90,899 and the girth bound is $\lfloor\log_{90898^4}N\rfloor$. This is **not** a claim of a logarithmic-girth planar subcubic construction.
- Theorem AF: a corresponding logarithmic-girth construction with the first change in the integral palette price at exactly fold $q$.
- Theorems AD–AN and U–AC give further constructions and classifications; see the manuscript for precise hypotheses.

## Verification and scope

The PDF, complete manuscript sources and the finite certificate experiment are the exact staged-edition artifacts. The staged edition reported its manifest and cheap verification checks passed. The prior full standalone Lean replay ended at Theorem AH; no fresh full replay of the entire 1,981-module edition through AN was recorded at this draft's preparation. The newer results are therefore presented as research-draft mathematical claims, not as having a fresh full kernel replay or independent review.

The accompanying [proof audit](papers/01-fractional-chromatic-denominators/PROOF-AUDIT.md) retains the edition's original declaration references; the expanded formal library is not part of this initial manuscript-source export. Its relative declaration links may not resolve here. The repository's earlier public release and its older formal library remain unchanged, and this draft does not supersede them or create a new release tag. Coauthor review and additional literature comparisons remain outstanding.

For the exact finite rational certificate experiment, from the folder of the manuscript run:

```sh
python3 experiments/exact-rise-lp/verify_certificate.py
```

Compile the LaTeX source in that folder with a standard TeX Live distribution and repeated pdflatex passes, as required for cross-references. The source and manuscript are distributed under the repository's existing manuscript license, CC BY 4.0; code and experiments retain the existing MIT license. See [LICENSE](LICENSE).
