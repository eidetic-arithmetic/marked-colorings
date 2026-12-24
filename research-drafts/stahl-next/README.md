# Marked losses and higher uniformity — research draft

Public research-draft snapshot of the continuation of Jason Gray's marked-coloring program, 23–24 December 2026 (sixth edition, adding exact marked distances, new residue-four base orders and Fourier-cube robustness). The source notes and computations are preserved exactly from the pinned research revision. This is an additional draft, not a replacement of the earlier [all-orders size-four manuscript](../stahl-four-all-orders/README.md) or its [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).

[Original continuation guide](stahl-next/README.md) · [Research handoff](stahl-next/HANDOFF.md) · [Four-subset theorem](stahl-next/four.md) · [Five-subset theorem and frontier](stahl-next/five.md) · [Distance to a cheaper cover](stahl-next/robustness.md) · [Local palette theorem](stahl-next/neighborhoods.md) · [Verification](VERIFICATION.md) · [Source and checksum manifest](SOURCE-BLOBS.tsv)

## 1. Every four-subset fold with arbitrary marked losses

The earlier full affine size-four price is strengthened. For $n\ge8$, $q\ge1$, $0\le r<4$ and arbitrary nonnegative integer point marks $e_i$, write $E=\sum_i e_i$, $b=qn+E-7$, $h(b)=\max(5,12-b)$. Start with demand $4q-r+e(S)$ on four-sets and remove any multiset of at most $h(b)$ incidences, clipping at zero. The minimum palette remains

$$qn-2r+E.$$

Thus the cover survives **five arbitrary incidence losses at every order and fold**, and more at small palette sizes. The new combinatorial reduction and exact integer enumeration do not need the earlier SAT refutations. The [source proof](stahl-next/four.md) gives the cycle and matching reductions, variable tolerance, a new five-loss cycle extension lemma, capacity estimates, dual prices, retained independent sets and two-view restoration count. The source includes its exact Python checker and original output.

## 2. Size five: residue three closed at every order

The [double-demand theorem](stahl-next/five.md#theorems) now proves for **every** $n\ge10$ and positive integer $q$,

$$\chi_{5q-3}(KG(n,5))=qn-6.$$

It also obtains the affine price with arbitrary nonnegative integer point marks. Two-name descent gives all smaller residues $0,1,2$. The decisive new argument is [simultaneous center deletion](stahl-next/five.md#batch-deletion): choose several exceptional intersecting classes jointly and trim the residual marks while decreasing the ground order. The independently replayed [exact checker](stahl-next/five.py) eliminates the ten previously unresolved tests without SAT. Its residue-three table is empty. Residue four alone remains open at size five; possible **first** failures occur at orders 13–38, with at least four marked points needed at order 13. No unconditional conclusion at a later order follows merely from exclusion of a first failure there.

[Batch.lean](stahl-next/Batch.lean) contains a Lean proof of the all-rank integer surplus and pointwise trimming lemma, assuming the total surplus identity and complementary-pair inequality. It does not formalize the incidence counting, extremal bounds or recursion. The original source reports a Lean replay; this public edition copies it exactly, without independently rerunning Lean here.

[First public snapshot](https://github.com/eidetic-arithmetic/marked-colorings/tree/33c2bdd7d7e14c64e136798fcd4fd7db4ea58ca2/research-drafts/stahl-next) remains available. The [second edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/ebf55dabcc3c9766d1f227f15d34d8f1fa500fd3/research-drafts/stahl-next), pinned to Math `b6bdffb0f13657ca668bdb71f3e35d6654f0da00`, remains available too.

[Local palettes](stahl-next/neighborhoods.md) in particular prove the base-one affine price on twelve points, $4+\sum_i e_i$, for arbitrary integral point weights supported on at most two points. The sixth edition removes the support restriction at twelve points; see below.

## 3. Size five: all folds at twelve, new local proofs at thirteen

The [twelve-point theorem](stahl-next/twelve.md) gives price $4+W$ for demand $1+e(S)$ on five-subsets of twelve points, for every nonnegative integral point weighting of sum $W$. Together with the other residues, this settles all folds at twelve:

$$\chi_{5q-r}(KG(12,5))=12q-2r\quad(0\le r<5,\ q\ge1).$$

[Three marks at twelve](stahl-next/trace-bound.md#exact-price-for-three-marked-points) uses global forced-palette compatibility, including the retained minimal six-trace regression. [Two marks at thirteen](stahl-next/local-thirteen.md) and [three marks at thirteen](stahl-next/three-thirteen.md) give price $5+W$ at thirteen for arbitrary integral weights supported on at most two or three points, respectively. Their exact compressed clause certificates and standard-library unit-propagation checkers are included at the original paths. The three-mark proof is independent of the two-mark calculation. The unrestricted thirteen-point problem remains open.

A separate [perfect-matching theorem](stahl-next/matching-cube.md) proves the lower bound $W+2d+2$ for demand $d+e(S)$ on the $k$-subsets of $2k+2$ points taking at most one endpoint of each pair in a fixed perfect matching, for $2\le k\le5$ and every positive integer $d$. The bound is exact for $1\le d\le k$ and implies the full affine fold price at these orders. Its proof identifies the retained sets with cube edges and uses odd Boolean signs, Fourier projection and an influence budget, without a solver or extremal-family enumeration.

[Four losses on every matching](stahl-next/cube-loss.md) strengthens the twelve-point lower bound: for five-sets and base-one demand, saving a name requires at least four retained losses on every perfect matching, hence **at least 17 arbitrary missing incidences** in total. This proves survival after any sixteen losses, not exact optimality of seventeen.

[Two stages of cloning](stahl-next/forty.md), [pair approximation](stahl-next/pair-approximation.md), and [buying pairs](stahl-next/thirtynine.md) exclude all remaining first-failure profiles at orders 40 and 39. The newly narrowed frontier is orders 13–38 for first failures only; no claim of unconditional validity at 39 or 40 follows without excluding smaller failures. At thirteen a first failure must have support at least four.

## 4. Sharp finite distances with arbitrary marks

The [finite-template theorem](stahl-next/robustness.md) describes the minimum arbitrary incidence losses required to save one name at fixed set size and residue uniformly over unbounded nonnegative point marks. It supplies an eventual exact residue-one formula and a sharp residue-two leading coefficient. [Radius core](stahl-next/radius-core.md) and [endpoint deletion](stahl-next/endpoints.md) reduce strict improvements over the 27 construction to finitely many order/mass profiles through order 18. Earlier [restricted structural proofs](stahl-next/six.md), [triangle results](stahl-next/triangle-radius.md), and [shared-transversal matching prices](stahl-next/layers.md) remain available.

The sixth edition gives sharper local results, with repeated families permitted:

- [Nine points, arbitrary marks](stahl-next/marked-nine.md): exactly **30** missing incidences against $1+e(S)$ with $2+W$ intersecting four-set families. A shorter independent finite calculation also recovers the unmarked 30.
- [Ten points, arbitrary marks](stahl-next/marked-ten.md): exactly **27** missing incidences against $1+e(S)$ with $3+W$ families. This also gives the exact distance at every fold $4q-3$ with extra marks at ten. The proof uses residual demand and a maximal-family enumeration, ending in a vertex-cover budget.
- [Eleven points, no marks](stahl-next/eleven.md): four intersecting four-families cover at most **303** sets, attained by a star and disjoint-triple majorities; equivalently the sharp loss is 27. The [one-exception bounds](stahl-next/high-eleven.md) constrain first failures, and [signed prices](stahl-next/signed-eleven.md) exclude three mark units.
- [Eleven points, one mark unit](stahl-next/one-eleven.md): exactly **27** missing incidences. The remaining order-eleven case is two mark units, with orders 12–18 also open. Neither the eleven-point case for two units nor the universal lower bound 27 is established.

The [shared-transversal matching formula](stahl-next/layers.md) already gives the exact sum-of-matchings price for interchangeable colors on any bipartite conflict graph with arbitrary demands, and a fixed-data example of exact loss 37. Allocating across unequal eligibility classes remains separate. The [six-trace regression](stahl-next/trace-bound.md#minimal-six-trace-obstruction-to-local-orientation-sufficiency) continues showing why independent local orientations alone are not sufficient.

## Verification and edition history

These are research-draft written and computer-assisted proofs, not a full new Lean certification or independent specialist review. The exact [replay and scope record](VERIFICATION.md) distinguishes fresh computations, prior source-reported runs and unrun expensive checks. All source and fixture identities are in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) and [SHA256SUMS](SHA256SUMS). The older handoff is retained historically, not replaced by recent exploratory material. Earlier editions remain available, including the [fourth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/460285dbdd435d64e7993776c58b72a7761307eb/research-drafts/stahl-next) and [fifth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/48339cdc7afed465192872dba191c8cf52b32dc2/research-drafts/stahl-next).

All sibling dependency source copies are unchanged from the public all-orders edition. See [the dependency guide](stahl-four/README.md) and the separate [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).

