# The price of separating two vertices in graph multicoloring — research draft

**Nick Etz and Jason Gray (December 23, 2026).** This is a separate research supplement, not a replacement of Paper I or a release tag.

[Read the manuscript (PDF)](papers/01-edge-prices/Edge-Prices.pdf) · [LaTeX source](papers/01-edge-prices/paper.tex) · [Proof map](papers/01-edge-prices/PROOF-AUDIT.md)

## Results in the manuscript

- For distinct nonadjacent marks and values $p=\chi_f(G)\ge2$, $k=\chi_f(K)$ of their common-neighbor graph, joining the marks raises the fractional price by at most $1/2+k/(2(p-1))$. The increase equals one exactly when $k=p-1$. The manuscript constructs sharp examples for every rational $p\ge3$ and fractional graph value $k\le p-1$.
- A single extremal graph with a prescribed proper row coloring realizes the named-list price envelope at every pair of marked lists; an arbitrary one-vertex demand profile is recoverable from two-vertex extension costs.
- In the three-color setting where the marks have the same color and their common neighborhood is independent, failure to color the joined graph at fold three with eleven names forces at least nine vertices and twenty joined edges. Equality at twenty edges determines the nonisolated marked graph up to marked isomorphism; equality in either size bound forces the full price table $3s+\lceil3D/4\rceil$ for fold $s$ and list distance $D$.

## Verification and reproducibility

The exact source is from the private Math staging checkpoint `22ed39a8ae9d14d253b3c40be3f5cc2b14566847`. All 95 original supplement files, including the original PDF, were matched against the staging SHA-256 manifest. The 84 new Lean modules are the full additional import closure of the six subject roots; all other local dependencies match the [pinned Paper I revision](https://github.com/eidetic-arithmetic/marked-colorings/tree/2d41db730536b4b6a39e08248a71959bddcd9992/research-drafts/paper-one-revision) by Git blob identity. The formalizations are not duplicated here. The six audit files request 307 declarations; [SUBJECT-AXIOMS.txt](SUBJECT-AXIOMS.txt) is the matching excerpt from the recorded staged combined axiom audit (source receipt blob `32c1acadcd9888485d75dbf1e93460bdbae73de4`), not a new execution.

The December 23 staging record (Math `a000460b2e81f463b66243a6f59fea97eb1bd177`) reports successful **combined** standalone verification, including the edge-price supplement, with 2,065 modules, 38,995 declarations and 29,407 theorems replayed, and a proof map of 364 statements and 5,213 entries. The wider combined tree includes other work not published in this supplement; the public overlay below retains the pinned base root and builds the six subject roots directly. Its full replay has **not** been rerun during this transfer. No external priority or independent peer-review claim follows from the replay record.

From a clean checkout of the public repository, run:

```sh
cd research-drafts/edge-prices
sha256sum -c SHA256SUMS
python3 assemble.py /tmp/edge-prices-verify
cd /tmp/edge-prices-verify
bash scripts/check_edge_prices.sh
```

Install the pinned Lean 4.36.0 toolchain and Mathlib dependencies as described in [the base edition](../paper-one-revision/README.md). The assembler checks the exact Git blob hashes before copying the base and supplement into a fresh directory. The original verification script builds the six subject roots, prints and checks the selected declarations' axiom dependencies, and replays their local import closure. See [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) and [BASE-FORMAL-BLOBS.tsv](BASE-FORMAL-BLOBS.tsv) for the exact source and base manifests.

Existing public papers and tags are unchanged; the broader companion *Independent Boundary Conditions in Graph Multicoloring* remains separate. The manuscript and source are CC BY 4.0; Lean code and scripts use the repository's [MIT license](LICENSE).
