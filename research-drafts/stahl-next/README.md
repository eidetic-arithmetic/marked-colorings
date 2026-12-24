# Marked losses and higher uniformity — research draft

Public research-draft snapshot of the continuation of Jason Gray's marked-coloring program, 23–24 December 2026 (thirteenth edition, all size-five folds at fourteen and a sharper fifteen-point test). The source notes and computations are preserved exactly from the pinned research revision. This is an additional draft, not a replacement of the earlier [all-orders size-four manuscript](../stahl-four-all-orders/README.md) or its [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).

[Original continuation guide](stahl-next/README.md) · [Research handoff](stahl-next/HANDOFF.md) · [Four-subset theorem](stahl-next/four.md) · [Five-subset theorem and frontier](stahl-next/five.md) · [Distance to a cheaper cover](stahl-next/robustness.md) · [Local palette theorem](stahl-next/neighborhoods.md) · [Verification](VERIFICATION.md) · [Source and checksum manifest](SOURCE-BLOBS.tsv) · [Large fixture reassembly](SPLIT-FIXTURES.md)

## Thirteenth-edition highlights and scope

- **Size four, [sharp single-name distance](stahl-next/distance.md#theorem).** The new computer-assisted research-draft proof states that for demand $4q-3+e(S)$, with $q\ge1$ and arbitrary nonnegative integral point marks of sum $W$, using one fewer than the optimal $qn-6+W$ colors forces exactly **35 missing incidences at $n=8$, 30 at $n=9$, and 27 at every $n\ge10$** as the minimum possible loss. Repeated missing incidences at a set are allowed. The retained-search source reports completing the last unmarked thirteen-point row, with 445,815,240 final prefixes, 1,194 graphs, 149,894 two-color nodes, and no survivor. This very large final search is source-reported, **not independently replayed** here. The exact proof dependencies and checkers are provided; the earlier independent replay of nine local clause certificates does not verify this search.
- For **every** four-set fold $4q-r$, $0\le r<4$, and every mark vector, the full price survives any $R_4(n)-1$ missing incidences. The sharp **common** tolerance is 26; individual sharpness in each other residue is not asserted. In fixed higher rank $k\ge4$ at residue three the sharp leading term is $27\binom{n}{k-4}$ (see [consequences in higher ranks](stahl-next/distance.md#consequences-in-higher-ranks)).
- **Size five, base-one: [four weighted points at every order](stahl-next/four-marks.md#theorem)** claims exact price $n-8+W$ for every $n\ge10$ and arbitrary nonnegative integral weights supported on at most four points. This extends the earlier three-mark theorem. A first failure of the last residue now requires at least **five distinct residual marks**. The possible first-failure interval is now 15–36. **[All folds at fourteen points](stahl-next/fourteen.md#theorem)** gives the exact price $6+W$ at base one for arbitrary nonnegative integral point weights, hence $\chi_{5q-4}(KG(14,5))=14q-8$ for every positive integer $q$ (in particular $\chi_6=20$). This is a written computer-assisted proof, not a full Lean theorem. [At fifteen points](stahl-next/fifteen-weights.md#result) a minimum-mass first failure can only have weights at most three. The joint sufficient tests are fold 16 at order 15 (predicted price 52), 26 at orders 16–22, 21 at 23–35 and 16 at 36 (predicted price 136). Those tests remain **unresolved**; see [the frontier](stahl-next/five.md#theorems).
- The new [six-loss matching estimate](stahl-next/six-losses.md#theorem) states that at twelve points every perfect matching retains at least six losses in a one-name saving with arbitrary marks, hence at least **25** missing incidences on the whole ground. This is a lower bound, not an exact distance. The [six-center](stahl-next/six-centers.md) and [retained-fourteen](stahl-next/retained-fourteen.md) arguments refine the largest-mark restrictions; see the verification record for independently replayed small Python checks versus source-reported C++ computations.
- All four two-mark and all five three-mark refutations have been independently replayed to the empty clause from checksum-verified public files, including the exactly reconstructed case 43. They are prior, distinct local results. The [large fixture reassembly instructions](SPLIT-FIXTURES.md) remain unchanged.
- The [twelfth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/f4254e4fe2af45928fd843e7970e430975ae496c/research-drafts/stahl-next), [eleventh edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/03538df9cecac171cd9855a0c0e1636b30d50a80/research-drafts/stahl-next), [tenth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/df881e2cadc11de5ef4994ba8cb78c9ce2eead10/research-drafts/stahl-next), [ninth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/b4fbb081e5d9cb39e263f7a0e1847b3d014c2939/research-drafts/stahl-next), and all earlier editions remain available. The current sources are pinned to Math `e71343f7155b08721b1b4731c85f6573363f97ca`. This is not a complete new Lean verification or an independent specialist proof review.

## 1. Every four-subset fold with arbitrary marked losses

The earlier full affine size-four price is strengthened. For $n\ge8$, $q\ge1$, $0\le r<4$ and arbitrary nonnegative integer point marks $e_i$, write $E=\sum_i e_i$, $b=qn+E-7$, $h(b)=\max(5,12-b)$. Start with demand $4q-r+e(S)$ on four-sets and remove any multiset of at most $h(b)$ incidences, clipping at zero. The minimum palette remains

$$qn-2r+E.$$

This earlier bound is superseded by the [new sharp common tolerance 26](stahl-next/distance.md#theorem) at every order and fold. The new combinatorial reduction and exact integer enumeration do not need the earlier SAT refutations. The [source proof](stahl-next/four.md) gives the cycle and matching reductions, variable tolerance, a new five-loss cycle extension lemma, capacity estimates, dual prices, retained independent sets and two-view restoration count. The source includes its exact Python checker and original output.

## 2. Size five: residue three closed at every order

The [double-demand theorem](stahl-next/five.md#theorems) now proves for **every** $n\ge10$ and positive integer $q$,

$$\chi_{5q-3}(KG(n,5))=qn-6.$$

It also obtains the affine price with arbitrary nonnegative integer point marks. Two-name descent gives all smaller residues $0,1,2$. The decisive new argument is [simultaneous center deletion](stahl-next/five.md#batch-deletion): choose several exceptional intersecting classes jointly and trim the residual marks while decreasing the ground order. The previously independently replayed [exact checker](stahl-next/five.py) eliminates the ten previously unresolved tests without SAT. Its residue-three table is empty. Residue four alone remains open at size five; possible **first** failures occur at orders 15–36. No unconditional conclusion at a later order follows merely from exclusion of a first failure there.

[Batch.lean](stahl-next/Batch.lean) contains a Lean proof of the all-rank integer surplus and pointwise trimming lemma, assuming the total surplus identity and complementary-pair inequality. It does not formalize the incidence counting, extremal bounds or recursion. The original source reports a Lean replay; this public edition copies it exactly, without independently rerunning Lean here.

[First public snapshot](https://github.com/eidetic-arithmetic/marked-colorings/tree/33c2bdd7d7e14c64e136798fcd4fd7db4ea58ca2/research-drafts/stahl-next) remains available. The [second edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/ebf55dabcc3c9766d1f227f15d34d8f1fa500fd3/research-drafts/stahl-next), pinned to Math `b6bdffb0f13657ca668bdb71f3e35d6654f0da00`, remains available too.

[Local palettes](stahl-next/neighborhoods.md) in particular prove the base-one affine price on twelve points, $4+\sum_i e_i$, for arbitrary integral point weights supported on at most two points. The later editions remove the support restriction at twelve, thirteen and fourteen; see below.

## 3. Size five: all folds at twelve, thirteen and fourteen

The [twelve-point theorem](stahl-next/twelve.md), [thirteen-point theorem](stahl-next/thirteen.md) and [fourteen-point theorem](stahl-next/fourteen.md) give exactly $n-8+W$ names for base-one demand $1+e(S)$ on five-subsets at $n=12,13,14$, for arbitrary nonnegative integral weights of sum $W$. Together with the earlier residues, these settle every fold:

$$\chi_{5q-r}(KG(n,5))=qn-2r\quad(n=12,13,14;\ 0\le r<5;\ q\ge1).$$

At thirteen, the [six-profile reduction](stahl-next/large-thirteen.md) and new degree-variance, shadow and exception-group calculations establish the arbitrary-mark result rather than just the earlier support-three theorem. The finite exact checker is [thirteen.py](stahl-next/thirteen.py). [Ordered repair](stahl-next/repair.md) is a separate general technique for transferring exception memberships without increasing individual losses.

[One mark at fourteen](stahl-next/one-fourteen.md) gives price $6+w$ for every nonnegative integer weight $w$ on a single point. Its local assertion is that some nine points see at least five names in every disjointness coloring of the five-sets of thirteen points, with no bound on total names. The [seven-point obstruction](stahl-next/seven-fourteen.md) and the two pair/wedge clause certificates supply finite ingredients. All exact certificates and checkers are included. These are earlier local ingredients. The new [fourteen-point proof](stahl-next/fourteen.md) uses assignment of the remaining unit marks, matching obstructions, and a cyclic order making the exception sites unstable; its finite charge and cycle tests are given by [fourteen.py](stahl-next/fourteen.py).

The [perfect-matching theorem](stahl-next/matching-cube.md) retains the lower bound $W+2d+2$ for demand $d+e(S)$ on the rank-$k$ sets of $2k+2$ points taking at most one endpoint of each fixed pair, for $2\le k\le5$ and positive integer $d$ (exact for $1\le d\le k$). [Four losses on every matching](stahl-next/cube-loss.md) gave at least 17 missing incidences to save a name at twelve for base-one demand and all marks; the ninth-edition [five-loss estimate](stahl-next/five-losses.md) raises this to at least **21**, and the eleventh-edition [six-loss theorem](stahl-next/six-losses.md) raises it further to **25**, without claiming exactness. [The square-cube result](stahl-next/square-cube.md) shows the analogous singleton price $5+w$ at $2k+3$ after forbidding the ordinary matching, for ranks two through five; at thirteen this allows five arbitrary missing incidences. The six new compressed cube and fourteen-point certificates are separate from the earlier two- and three-mark certificates.

[Pair approximation](stahl-next/pair-approximation.md), [buying pairs](stahl-next/thirtynine.md), [pairs at both endpoints](stahl-next/thirtyeight.md) and [repeated traces](stahl-next/thirtyseven.md) exclude the remaining first-failure profiles at 39, 38 and 37, after the earlier exclusion of 40. The earlier exclusion of 37–40 and the new order-14 closure reduce the unresolved first-failure interval to **15–36**, not a proof at all later orders in isolation.

### New structural refinements for the size-five frontier

The [restriction bound](stahl-next/projection.md#theorem) controls projections of maximal intersecting families of size at most the triangle family for ground orders through 36. In particular, a class of size at most 726 on fifteen points retains at most 552 on fourteen, 410 on thirteen, and 293 on twelve. This supports the [fifteen-point weight exclusion](stahl-next/fifteen-weights.md#result), not a proof of the remaining fold at fifteen.

[Two tracks](stahl-next/two-tracks.md) and [the selection lemma](stahl-next/turn-palettes.md#theorem) exclude a reversal of two disjoint active triples linked by active four-sets in the stated five-mark palette model, the latter allowing arbitrary weights. [The four-set graph](stahl-next/fourset-graph.md#theorem) excludes odd simple cycles of length at least five when adjacency is intersection size at most one; in the triangle-free two-name alternative the active four-sets split into two 2-intersecting families. [An exact parity test](stahl-next/two-name-parity.md#what-the-test-decides) characterizes simultaneous fillings of specified two-name boundaries with the choices through size five fixed. These are structural reductions under their written hypotheses, not the all-order last-residue formula.

## 4. Sharp finite distances with all marks

The [finite-template theorem](stahl-next/robustness.md) describes the minimum arbitrary incidence losses required to save one name at fixed set size and residue uniformly over unbounded nonnegative point marks. It supplies an eventual exact residue-one formula and a sharp residue-two leading coefficient.

For base-one demand on four-subsets, with $n-7+W$ intersecting families, the exact minimum total deficit is now:

| Ground order | Arbitrary integral marks |
| --- | ---: |
| [8](stahl-next/distance.md) | 35 |
| [9](stahl-next/marked-nine.md) | 30 |
| [Every order from 10](stahl-next/distance.md) | 27 |

All statements allow repeated families. The eleven-point theorem combines the earlier unmarked and single-mark results with the nonstar restriction and [restoration test](stahl-next/two-eleven.md#restoring-two-exceptions) for two marks, and the previous mass reduction. The [nonstar bounds at ten](stahl-next/nonstar-ten.md) strengthen the one- and two-unit lower bounds to 29 and 28 when all families are nonstars, including after restriction from a larger ground.

The [neighborhood price](stahl-next/neighborhood-price.md), [center-loss](stahl-next/center-loss.md) and [three-mark-unit exclusion](stahl-next/three-loss.md) now reduce a first strict improvement below 27 to orders **12–17 and at most two mark units**, at most one at order 17. The tenth-edition reduction strengthened this to a single unmarked row on 13 retained points, with original first-improvement orders 13–17. The eleventh-edition source reports this last row excluded by exhaustive search, completing its unrestricted computer-assisted proof. That final search has not been independently replayed.

[Retaining the original pairs](stahl-next/retained-pairs.md) makes the five capacity bounds for a maximal intersecting nonstar four-family valid on every restriction to at least nine points, using only pairs retained from the original family; it charges individually for new transversals acquired by a completion. The improved two-pair bound is $K_m-\binom{m-7}{2}$.

[Outside points](stahl-next/outside-points.md) separates the exact unconstrained finite-order problem from the constrained smaller-trace optimization controlling extensions. The earlier stabilization cutoffs (39 with marks and 17 without) were part of the route to the new sharp result at every order. One cannot silently impose smaller-trace acceptance on an arbitrary finite marked palette; the new averaging lemma gives a sufficient condition using available outside points.

## 5. The exact cost of saving two names

[Two savings](stahl-next/two-savings.md) gives **exactly 70 losses** on every ground of size $n\ge8$, with arbitrary nonnegative integral weights and $n-8+W$ intersecting four-families against $1+e(S)$. Equivalently at fold $4q-3$ with extra marks of total mass $w$, it costs exactly 70 missing incidences to use $qn-8+w$ names. Equality uses full stars away from eight unmarked points and one star per mark. The theorem also forces at least 44 individual memberships outside selected ground subsets in a hypothetical single-name saving below 27, yielding further constraints. The proof uses the stated capacity results and a finite exact overlap and purchase checker.

The earlier [shared-transversal matching formula](stahl-next/layers.md) and [minimal six-trace regression](stahl-next/trace-bound.md#minimal-six-trace-obstruction-to-local-orientation-sufficiency) remain separate useful results.

## Verification and edition history

These are research-draft written and computer-assisted arguments. The [verification record](VERIFICATION.md) distinguishes fresh checkers and exact clause replays from the source-reported expensive searches; no complete new Lean certification or independent specialist proof review is claimed. Exact source and certificate identities are in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) and [SHA256SUMS](SHA256SUMS). The prior handoff remains available in the pinned eighth edition; the current handoff is a source-exact mathematical frontier. The [sixth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/b79de8bdd1d6edbeac3f8161dac8633172709dd1/research-drafts/stahl-next) and all earlier commits remain available.

All sibling proof dependencies remain unchanged from the public all-orders edition. See [the dependency guide](stahl-four/README.md) and the separate [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).
