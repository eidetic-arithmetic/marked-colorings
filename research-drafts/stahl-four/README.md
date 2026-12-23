# Marked Residual Covers and the Size-Four Frontier of Stahl's Conjecture

**Later edition:** [The all-orders research draft, 23 December 2026](../stahl-four-all-orders/README.md), contains the subsequent argument closing all remaining tests. The earlier source snapshot below is retained; its frontier statement describes its own edition.

**Research draft · 21 December 2026.** Jason Gray; assisted by OpenAI Astra.

[Read the paper (PDF)](Stahl-Four.pdf) · [LaTeX source](Stahl-Four.tex) · [Independent finite-certificate audit](CERTIFICATE-AUDIT.md) · [Recorded verification receipt](verification-receipt.json)

## Main results

The manuscript proves Stahl's formula at every fold for both $KG(11,4)$ and $KG(12,4)$:

$$
\chi_{4q-r}(KG(n,4))=nq-2r,\quad n\in\{11,12\},\ q\ge1,\ 0\le r<4.
$$

In particular, the 13-fold and 45-fold prices on eleven points are 38 and 126, respectively; the 17-fold price on twelve points is 54. It also proves that arbitrary nonnegative integer point marks of total weight $E$, with demand $1+e(S)$ at vertex $S$, have exact price $n-6+E$ on eleven and twelve points. At nine through eleven points the price survives removal of one incidence at any specified vertex. The manuscript establishes more specific pair-loss results at eleven and twelve and the one-mark price eight on thirteen points. The latter is not an all-fold result for thirteen points.

The proof retains pointwise demands in the first-failure reduction. Structural arguments using complementary pairs, intersecting-family degree spectra, Schrijver cycles, and cited extremal results reduce the required exclusions to 26 canonical Boolean refutations. Independent initial-formula reconstruction and reverse-unit-propagation checking validate those refutations. A fractional construction explains the limitation of separate weighted family capacities.

## Reproduce

From this directory, with Python 3.10 or later and a C++17 compiler:

```sh
python3 verify_all.py
```

No SAT solver or third-party Python package is needed for replay. The optional search generators use PySAT; a bounded search that does not decide its instance is not proof evidence. All 26 archived CNF/refutation pairs, their metadata, and the 11 component scripts are included. The [recorded successful receipt](verification-receipt.json) comes from the source edition; no new full replay is claimed for this publication. The scripts rewrite generated receipts, so use a scratch checkout for replay.

To build the paper with standard LaTeX packages and latexmk:

```sh
latexmk -pdf -halt-on-error Stahl-Four.tex
```

The earlier arithmetic reduction cited in the manuscript is available in [Counting comparison](COUNTING-COMPARISON.md), together with its [integer checker](counting/stahl_counts.py) and [Lean arithmetic lemmas](counting/StahlBounds.lean). These are supplementary inputs, not a Lean formalization of the all-fold theorem. The finite refutations and written structural arguments have different verification roles. The current research draft has not undergone an independent human referee review.

## Remaining global size-four problem

The nineteen sufficient tests on ground sizes 13–31 still remain, according to [the frontier table](frontier.json) and the paper's final corollary. The largest tested fold is 17. Exclusion of 32 as a **first** failure does not independently settle its every-fold prices. The global remainder-one range through size eleven and remainder-two range through size six already appeared in the literature; see the attribution in the paper and counting comparison. No priority claim beyond the scope of the comparison is made.

The manuscript and source files here are a separate research draft; Paper I and its previous public research revision are unchanged.

The [source-blob manifest](SOURCE-BLOBS.tsv) records every archived manuscript, certificate, checker, metadata, and arithmetic-input blob. Verify individual identities with `git hash-object <path>`; the separate certificate metadata records the decompressed formula and proof SHA-256 values.
