# Sharp denominators and prescribed fractions — research draft

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

**27 December 2026 UTC continuation.** [Degree-four transition](transition-marks.tex) strengthens the lower bound to $(3\sqrt2-o(1))\sqrt Q$ vertices for the longest lists at price three and degree four, with $s/(\sqrt Q\log_2Q)\to\infty$; a variational lower bound holds at transition scale. [Triangular marks](triangular-marks.tex) determine the minimum number of output endpoints for every numerator of denominator $Q$: if $m(m+1)/2\ge Q$ first holds at $m$, then exactly $m+2$ endpoints suffice and are necessary including zero (or $m+1$ without zero), with $O(m)$ total vertices at price three and degree four including joins. The endpoint count is exact; matching total-order asymptotic at transition remains open. [Checker](check_triangular_marks.py) verifies local grid and sector pin tests in source; no fresh replay here. [Main text](cost.tex), source snapshot `b71a940e35119edcd0ad578a45dc7c83e4923d1b`; [prior edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/221523d602344d8fa4592bea8e80fb8e53e0e096/research-drafts/sharp-denominators-2026-12-26) preserved.

## Previous edition (historical)

# Sharp denominators and prescribed fractions — research draft

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

**27 December 2026 UTC continuation.** [The degree-four transition](transition-marks.tex) adds a new lower bound for the worst simultaneous list cost through the square-root transition. At fixed maximum degree four and price three, when the list length divided by $\sqrt Q\log_2 Q$ tends to infinity, the lower bound is $(5/\sqrt2-o(1))\sqrt Q$ vertices. The sharper dictionary bound $L\le2N/5$ uses two indispensable, far-separated endpoints and counts the degrees consumed by their marks. The theorem also gives a variational lower bound for list lengths on the transition scale, for every fixed degree limit from four upward; no matching upper bound at the transition is asserted here. The exact [main TeX source](cost.tex) already credits both authors and includes the new section. Source pin `25748f58a23ec076830c06a9d3981af0fd1a87bb` (06:42:18 UTC); [preceding credited edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/ca89ed515287ff1fc282d00de77a3d34e0998488/research-drafts/sharp-denominators-2026-12-26) remains intact. Exact source file identities recorded, no fresh proof audit, Lean or TeX rebuild.

## Previous edition (historical)

# Sharp denominators and prescribed fractions — research draft, 26 December 2026 UTC

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Attribution-only edition: manuscript credit lines and corresponding PDF metadata have been added. Mathematical text and verification artifacts are unchanged. [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) maps original public file hashes to credited files; the pre-credit [exact public snapshot](https://github.com/eidetic-arithmetic/marked-colorings/tree/fd4478d39657b22de73f3971ec36f0325034c421/research-drafts/sharp-denominators-2026-12-26) and its SOURCE-BLOBS.tsv retain original source identity. PDF credit lines use blank margin space without reflow; previous title and acknowledgments remain intact. [Checksums](SHA256SUMS) cover the current credited edition. Standalone TeX source title credit is updated; historical input fragments and checkers are unchanged.

Nick Etz and Jason Gray. Source checkpoint `720b58f06531e043173edf2e2488b271d00bea23` (22:44:47 UTC). [Prior public edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/24b07d589b8761536bed9d6555d6296a98cc01eb/research-drafts/sharp-denominators-2026-12-26) remains in history.

## Further sharp results

- [Three classes of paths](four-linear.tex): at fractional chromatic price exactly 3 and maximum degree four including insertion, the full determinant scale is achieved with **linear** logarithmic error: a strictly positive one-edge jump at most exp(-N log N/2 + O(N)), first tight fold and reduced denominator at least exp(N log N/2 - O(N)). This resolves the larger-error bound at the same price and degree in the previous edition.
- [Prescribed first tight folds](four-precision.tex): for every large Q, least order at price three and degree four with first tight fold exactly Q is 2T+O(T/log T), where T log T=log Q. Single arbitrary dyadic fractions and reciprocals meet that error; general numerators have the explicitly stated weaker uniform remainder. [Reports](four-reports.tex) describes the permutation queries.
- [Long lists](long-lists.tex) and [both marked vertices](larger-lists.tex): sharp worst-case order for growing lists of length s=o(sqrt(Q) log Q), at fixed degree Δ≥4. Put a=(Δ-2)/2, H=log₂ Q, E=log₂(sH), F=log₂(QE²/s²); the claimed order is (1+o(1))sF/(aE), with all stated extension and degree conditions.
- [Layer-certificate obstruction](four-obstruction.tex) establishes that the tighter order for reciprocals/dyadic fractions cannot generically be attained for arbitrary fractions solely by the small-core layer-maxima construction.

These are written research proofs, not end-to-end formalizations. The three new original Python checks were independently replayed; see [verification](VERIFICATION.md). The source checkpoint has no original PDF. Compile the exact [master TeX](cost.tex) with its complete same-folder input set.

## Earlier edition (historical)

Nick Etz and Jason Gray. Exact research companion [The cost of a marked coloring](cost.tex), pinned to Math commit `a4ef9a0ccba50b4703186802d6ab6147781b07ed` (20:41:55 UTC). The [previous edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/1c7c8f4ef30614f6974a8282833669d3b487fdeb/research-drafts/sharp-denominators-2026-12-26) is preserved in Git history.

## New results in this edition

- [Theorem 31](subcubic-sharp.tex): for every sufficiently large N, at maximum degree three, a graph at fractional chromatic price 9/4 admits a single inserted edge giving a strictly positive increase at most exp(-N log N/2 + O(N)); the first tight fold and reduced denominator after insertion have matching lower logarithmic scale. Thus log D_N^(3) = N log N/2 + O(N). The ladder and theta transfer notes are included.
- [Theorem 34](five-prescribed.tex): price-three degree-five exact prescribed fractions reach the order 2T + O(T log log T / log T); single-edge insertion also attains the full N log N/2 + O(N) logarithmic scale.
- [Theorem 35](four-paths.tex): at price three and degree four, the full leading determinant coefficient and single-edge scale are attained with O(N sqrt(log N log log N)) logarithmic error. Improving this to O(N) here remains open.
- [Theorem 37](four-prescribed.tex): every sufficiently large reduced denominator Q, every reduced p/Q in [0,1], is exactly represented at price three and maximum degree four including mark joins, on at most 2T + O(T sqrt(log log T / log T)) vertices, where T log T = log Q. Degree four is optimal at price three for nonintegral exact singleton representation by Brooks' theorem.
- [List budgets and valuation](list-prescribed.tex), [remaining incidences](spare-prescribed.tex): Theorems 41–42 identify the least degree budget achieving order (2+o(1))T uniformly for a fixed list of s fractions as s+3, and max(4,s+2) on powers of two (the degree floor is four). See the precise quantifiers and valuation ranges in the source.

See [verification](VERIFICATION.md), [exact source identities](SOURCE-BLOBS.tsv) and [SHA-256 manifest](SHA256SUMS). No new PDF or full independent written proof/Lean audit is claimed.

## Previous edition (historical)

Nick Etz and Jason Gray. Exact research companion [The cost of a marked coloring](cost.tex), source checkpoint `819a4e54b78d9cece8a2a90b58d3def70abfb1c3` (18:41:29 UTC). Prior [edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/60a8e19888a12623abf54caf14949b9cafc7fbcb/research-drafts/sharp-denominators-2026-12-26) is preserved in Git history; Paper I and its certified release are untouched.

## New fixed-degree result

[Theorem 28 (Twenty neighbors)](constant-degree.tex) proves the sharp full determinant scale at maximum degree **twenty**, including the inserted edge: for every sufficiently large N a price-three N-vertex graph has a nonedge e with 0 < χ_f(G+e)−3 ≤ exp(−N log N/2 + O(N)); its first tight fold and the new reduced denominator are at least exp(N log N/2−O(N)). The earlier unrestricted upper bound matches this scale. The new construction retains the coefficient of a product when two signs change and reuses test vertices as later tests; the batched graph bounds degree while preserving the target array constraints.

The original [finite checker](check_constant_degree.py) is included. A fresh exact-integer translation passes 164,328 admissions at both signs for m=7,31,127,255; perturbation and degree checks pass, attaining degree 20 in the tested batch graph at m=255. This is not a proof audit of the asymptotic construction nor new Lean or TeX verification. See [verification](VERIFICATION.md), [source identity](SOURCE-BLOBS.tsv) and [checksums](SHA256SUMS). Earlier results below are historical.

## Prior edition

# Sharp denominators and prescribed fractions — research draft, 26 December 2026 UTC

Nick Etz and Jason Gray. Exact research companion [The cost of a marked coloring](cost.tex), source checkpoint `18732d6e387aba63164cdbca12144ac2569bd4f2` (14:41:37 UTC). This source-only continuation preserves the [earlier price-three edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/0c0839a2e6cf22daa026ed36c69f98562dff7b0a/research-drafts/sharp-denominators-2026-12-26); Paper I and its certified archive are unchanged.

## New results

- [Theorem 20](rational-denominator.tex): at every fixed reduced rational price p/k>2, a graph already tight at fold k has a nonedge whose ends share mass one in every optimum and whose insertion strictly raises the fractional chromatic number by at most exp(−N log N/2 + O_{p,k}(N)). The new denominator and largest first tight fold have the corresponding sharp logarithmic scale. The construction keeps O(N) error even at price 2+1/floor(sqrt(N)/log N). With constrained degree or growing numerator use the stated error terms.
- [Theorems 22–23](higher-tensor.tex), [binary address version](binary-core.tex): high-order tensor and compressed-address constructions approach the odd-cycle limit. [Theorems 24–26](bipartite-den.tex) supply determinant bounds after conditioning across bipartite pieces.
- [Theorem 27](repeated-blocks.tex): for every odd 3 ≤ g ≤ c₀N, with sufficiently small absolute c₀, the largest logarithm of a reduced fractional chromatic denominator and, separately, of a first tight fold among N-vertex graphs of odd girth at least g is Θ(min(N log N, N²/g)). The lower examples have odd girth exactly g. A separate construction at starting price 2+1/k, g=2k+1, gives the same logarithmic scale for a strictly positive one-edge rise; the precise theorem uses p≤c₀N and edge mass 1/k. The transition in scale is g≈N/log N, not an assertion of coefficient 1/2 under the constrained range. The range does not extend to g=N: for odd N the only nonbipartite graph with odd girth N is the cycle C_N, since any chord creates a shorter odd cycle. Its reduced denominator is (N−1)/2.
- Contrast at exactly two: a graph of fractional chromatic number two is bipartite. A positive one-edge rise requires an odd cycle, yielding minimum positive rise 1/floor((N−1)/2) for N≥3; closing a path on that many odd-order vertices and padding realizes the bound. This is an elementary observation, not a priority claim.

[Verification and reproduction](VERIFICATION.md) · [Source manifest](SOURCE-BLOBS.tsv) · [Checksums](SHA256SUMS). The complete companion and all eleven TeX inputs are present. The original supplementary transfer notes [rings](rings.md) and [intervals](intervals.md) retain their historical links; the needed circle and product proofs appear in the companion itself. The written proofs are research drafts. The source reports an independent review through Theorem 26 and finite checks for 27; that is not independent review of Theorem 27 or formal certification.

## Earlier edition (historical)

# Sharp denominators and prescribed fractions — research draft

26 December 2026 UTC. Exact source from Math checkpoint `5c4d7833eec64c3614aa95c1365febabb65be841` (12:41:31 UTC). The companion *The cost of a marked coloring* is by Nick Etz and Jason Gray; the original author statement is retained in [cost.tex](cost.tex). This is a source-only research draft, not a replacement for Paper I or a new Lean certification.

- [Theorem 14](sharp-denominator.tex): the leading constant for the largest reduced fractional chromatic denominator, largest first tight fold, and reciprocal of the least positive single-edge increase from an integer is 1/2 on the N log N scale.
- [Theorem 15](tensor-denominator.tex): the error improves to O(N) and the single-edge construction starts at fractional chromatic number exactly three. More precisely the logarithm of each extreme is N log N / 2 + O(N). Common rectangular tests preserve both coordinate sums and give an explicit least tight-fold multiple. 
- [Theorem 16](sparse-denominator.tex): every degree bound D tending to infinity retains the leading 1/2; fixed degree four gives at least 1/14 (not claimed sharp). For D > an absolute D0 and (D+1)^g <= N^(1/4), the stated sparse girth construction gives the bound with factor 1+9/(D-D0). In particular degree ceil(log N) permits the O(N) error and girth on the order log N/log log N, including the added edge.
- [Theorem 17](prescribed-denominator.tex): the least order to force a given reduced fraction p/Q is asymptotic to 2 log Q / log log Q, uniformly in p, even under any degree limit tending to infinity; the exact singleton is realized at multiples of Q.
- [Theorem 18](joint-denominator.tex): shared numerator tables attain the worst-case minimum order Θ(T + sqrt(t log(1+Q/t))), T log T=log Q, t=min(s,Q), and the leading constant 2T in the smaller numerator regime stated there (no degree bound).

[Exact source manifest](SOURCE-BLOBS.tsv) · [Checksums](SHA256SUMS) · [Verification](VERIFICATION.md)

Compile cost.tex with the five same-directory LaTeX inputs. No original PDF exists at this checkpoint. 
