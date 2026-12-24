# Marked losses and higher uniformity — research draft

Public research-draft snapshot of the continuation of Jason Gray's marked-coloring program, 23–24 December 2026 (tenth edition, with the last marked retained rows excluded and new four-mark structural theorems). The source notes and computations are preserved exactly from the pinned research revision. This is an additional draft, not a replacement of the earlier [all-orders size-four manuscript](../stahl-four-all-orders/README.md) or its [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).

[Original continuation guide](stahl-next/README.md) · [Research handoff](stahl-next/HANDOFF.md) · [Four-subset theorem](stahl-next/four.md) · [Five-subset theorem and frontier](stahl-next/five.md) · [Distance to a cheaper cover](stahl-next/robustness.md) · [Local palette theorem](stahl-next/neighborhoods.md) · [Verification](VERIFICATION.md) · [Source and checksum manifest](SOURCE-BLOBS.tsv) · [Large fixture reassembly](SPLIT-FIXTURES.md)

## Tenth-edition highlights and scope

- **Size five, base-one: [three weighted points at every order](stahl-next/three-marks.md)** claims exact price $n-8+W$ for every $n\ge10$ and arbitrary nonnegative integral weights supported on up to three points. It uses a signed-face orientation and one extra symbol, giving an alternative proof independent of the preceding [one-mark](stahl-next/one-mark.md), [two-mark](stahl-next/two-marks.md) and [three marks at fourteen](stahl-next/three-fourteen.md) results. Every hypothetical first failure of the last residue now needs **at least four distinct residual marks at every order**, with the first-failure interval still **14–36**. The full last residue remains open.
- The [odd interlacing-pair theorem](stahl-next/rainbow-pairs.md), under local palette caps (no hypothesis of globally optimal palette size), establishes an odd number of interlacing rainbow pairs in every linear ordering and a path to a pair's reversal keeping its colors. With [palette growth](stahl-next/palette-growth.md), it forces a set of $m-3$ ordinary points seeing exactly $m-7$ names in a hypothetical three-mark saving at rank five. The subsequent three-mark theorem now excludes this case for support at most three. The [grouped-star price](stahl-next/star-prices.md) still reduces the sufficient fold tests to 26 at orders 14–22 and 21 at 23–36.
- The [five-loss matching estimate](stahl-next/five-losses.md) raises the arbitrary-mark twelve-point rank-five distance lower bound to **21**, not an exact distance. It uses an exhaustive finite sign calculation and a written argument.
- **Size four, single-name distance:** [retained-search](stahl-next/retained-search.md#replay) now excludes all twelve-point rows and all marked thirteen-point rows by strengthening the regular twelve-point one-mark bound to at least 33 losses for six regular colors. Every one-mark seven-color thirteen-point completion of loss at most 29 would need four exceptions off every ordinary point. The sole remaining retained row is unmarked `00` on 13 points (original first-improvement orders 13–17). The universal 27-loss theorem is still open. See the verification record for the independent replay scope.
- **Size five, four marks:** [Four weighted columns](stahl-next/four-columns.md) forces a rainbow Johnson triangle at fourteen points (ten ordinary points). [Four signs](stahl-next/four-signs.md) forces a maximum palette on the complement of an ordinary pair. [Four palettes](stahl-next/four-palettes.md) strengthens this to at least $m-5$ ordinary names and, for $m\ge12$ ordinary points, exactly $m-5$ names with two different classes each having at least three common points. These are structural restrictions on a hypothetical saving, not a solved new order. The possible first-failure interval remains 14–36.
- The previously missing two-mark case-4 proof fixture is now included intact and independently replayed to the empty clause. The new three-mark case 43 is included as two byte-exact [transport parts](SPLIT-FIXTURES.md), requiring one concatenation before the unchanged checker; it too independently replayed to empty clause with its prerequisite chain. All four two-mark and all five three-mark refutations have now independently replayed to empty clause from checksum-verified public files, including the exactly reconstructed case 43. See the [verification record](VERIFICATION.md) for actual replay scope, not a full Lean verification.
- The [ninth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/b4fbb081e5d9cb39e263f7a0e1847b3d014c2939/research-drafts/stahl-next), [eighth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/c54cb46411ec579dfc88a70ca25fd0a5ec90db21/research-drafts/stahl-next) and all earlier public editions are preserved. The current research handoff supersedes the older mathematical frontier without replacing earlier commits.

## 1. Every four-subset fold with arbitrary marked losses

The earlier full affine size-four price is strengthened. For $n\ge8$, $q\ge1$, $0\le r<4$ and arbitrary nonnegative integer point marks $e_i$, write $E=\sum_i e_i$, $b=qn+E-7$, $h(b)=\max(5,12-b)$. Start with demand $4q-r+e(S)$ on four-sets and remove any multiset of at most $h(b)$ incidences, clipping at zero. The minimum palette remains

$$qn-2r+E.$$

Thus the cover survives **five arbitrary incidence losses at every order and fold**, and more at small palette sizes. The new combinatorial reduction and exact integer enumeration do not need the earlier SAT refutations. The [source proof](stahl-next/four.md) gives the cycle and matching reductions, variable tolerance, a new five-loss cycle extension lemma, capacity estimates, dual prices, retained independent sets and two-view restoration count. The source includes its exact Python checker and original output.

## 2. Size five: residue three closed at every order

The [double-demand theorem](stahl-next/five.md#theorems) now proves for **every** $n\ge10$ and positive integer $q$,

$$\chi_{5q-3}(KG(n,5))=qn-6.$$

It also obtains the affine price with arbitrary nonnegative integer point marks. Two-name descent gives all smaller residues $0,1,2$. The decisive new argument is [simultaneous center deletion](stahl-next/five.md#batch-deletion): choose several exceptional intersecting classes jointly and trim the residual marks while decreasing the ground order. The independently replayed [exact checker](stahl-next/five.py) eliminates the ten previously unresolved tests without SAT. Its residue-three table is empty. Residue four alone remains open at size five; possible **first** failures occur at orders 14–36. No unconditional conclusion at a later order follows merely from exclusion of a first failure there.

[Batch.lean](stahl-next/Batch.lean) contains a Lean proof of the all-rank integer surplus and pointwise trimming lemma, assuming the total surplus identity and complementary-pair inequality. It does not formalize the incidence counting, extremal bounds or recursion. The original source reports a Lean replay; this public edition copies it exactly, without independently rerunning Lean here.

[First public snapshot](https://github.com/eidetic-arithmetic/marked-colorings/tree/33c2bdd7d7e14c64e136798fcd4fd7db4ea58ca2/research-drafts/stahl-next) remains available. The [second edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/ebf55dabcc3c9766d1f227f15d34d8f1fa500fd3/research-drafts/stahl-next), pinned to Math `b6bdffb0f13657ca668bdb71f3e35d6654f0da00`, remains available too.

[Local palettes](stahl-next/neighborhoods.md) in particular prove the base-one affine price on twelve points, $4+\sum_i e_i$, for arbitrary integral point weights supported on at most two points. The later editions remove the support restriction at twelve and thirteen; see below.

## 3. Size five: all folds at twelve and thirteen, one mark at fourteen

The [twelve-point theorem](stahl-next/twelve.md) and [thirteen-point theorem](stahl-next/thirteen.md) give exactly $n-8+W$ names for base-one demand $1+e(S)$ on five-subsets at $n=12,13$, for arbitrary nonnegative integral weights of sum $W$. Together with the earlier residues, these settle every fold:

$$\chi_{5q-r}(KG(n,5))=qn-2r\quad(n=12,13;\ 0\le r<5;\ q\ge1).$$

At thirteen, the [six-profile reduction](stahl-next/large-thirteen.md) and new degree-variance, shadow and exception-group calculations establish the arbitrary-mark result rather than just the earlier support-three theorem. The finite exact checker is [thirteen.py](stahl-next/thirteen.py). [Ordered repair](stahl-next/repair.md) is a separate general technique for transferring exception memberships without increasing individual losses.

[One mark at fourteen](stahl-next/one-fourteen.md) gives price $6+w$ for every nonnegative integer weight $w$ on a single point. Its local assertion is that some nine points see at least five names in every disjointness coloring of the five-sets of thirteen points, with no bound on total names. The [seven-point obstruction](stahl-next/seven-fourteen.md) and the two pair/wedge clause certificates supply finite ingredients. All exact certificates and checkers are included. Arbitrary marks at fourteen remain open; the all-order three-point-support theorem and the separate finite certificate transport are described above.

The [perfect-matching theorem](stahl-next/matching-cube.md) retains the lower bound $W+2d+2$ for demand $d+e(S)$ on the rank-$k$ sets of $2k+2$ points taking at most one endpoint of each fixed pair, for $2\le k\le5$ and positive integer $d$ (exact for $1\le d\le k$). [Four losses on every matching](stahl-next/cube-loss.md) gave at least 17 missing incidences to save a name at twelve for base-one demand and all marks; the ninth-edition [five-loss estimate](stahl-next/five-losses.md) raises this to at least **21**. [The square-cube result](stahl-next/square-cube.md) shows the analogous singleton price $5+w$ at $2k+3$ after forbidding the ordinary matching, for ranks two through five; at thirteen this allows five arbitrary missing incidences. The six new compressed cube and fourteen-point certificates are separate from the earlier two- and three-mark certificates.

[Pair approximation](stahl-next/pair-approximation.md), [buying pairs](stahl-next/thirtynine.md), [pairs at both endpoints](stahl-next/thirtyeight.md) and [repeated traces](stahl-next/thirtyseven.md) exclude the remaining first-failure profiles at 39, 38 and 37, after the earlier exclusion of 40. This reduces the unresolved first-failure interval to **14–36**, not a proof at all later orders in isolation.

## 4. Sharp finite distances with all marks, and the remaining finite problem

The [finite-template theorem](stahl-next/robustness.md) describes the minimum arbitrary incidence losses required to save one name at fixed set size and residue uniformly over unbounded nonnegative point marks. It supplies an eventual exact residue-one formula and a sharp residue-two leading coefficient.

For base-one demand on four-subsets, with $n-7+W$ intersecting families, the exact minimum total deficit is now:

| Ground order | Arbitrary integral marks |
| --- | ---: |
| [9](stahl-next/marked-nine.md) | 30 |
| [10](stahl-next/marked-ten.md) | 27 |
| [11](stahl-next/two-eleven.md) | 27 |

All statements allow repeated families. The eleven-point theorem combines the earlier unmarked and single-mark results with the nonstar restriction and [restoration test](stahl-next/two-eleven.md#restoring-two-exceptions) for two marks, and the previous mass reduction. The [nonstar bounds at ten](stahl-next/nonstar-ten.md) strengthen the one- and two-unit lower bounds to 29 and 28 when all families are nonstars, including after restriction from a larger ground.

The [neighborhood price](stahl-next/neighborhood-price.md), [center-loss](stahl-next/center-loss.md) and [three-mark-unit exclusion](stahl-next/three-loss.md) now reduce a first strict improvement below 27 to orders **12–17 and at most two mark units**, at most one at order 17. The tenth-edition reduction above strengthens this to a single unmarked row on 13 retained points, with original first-improvement orders 13–17. This is not an unrestricted proof of 27.

[Retaining the original pairs](stahl-next/retained-pairs.md) makes the five capacity bounds for a maximal intersecting nonstar four-family valid on every restriction to at least nine points, using only pairs retained from the original family; it charges individually for new transversals acquired by a completion. The improved two-pair bound is $K_m-\binom{m-7}{2}$.

[Outside points](stahl-next/outside-points.md) separates the exact unconstrained finite-order problem from the constrained smaller-trace optimization controlling extensions. The marked full rank-four distance stabilizes under zero extension **by order 39**, whereas the unmarked stabilization and the search for a first improvement reduce to order 17. One cannot silently impose smaller-trace acceptance on an arbitrary finite marked palette; the new averaging lemma gives a sufficient condition using available outside points.

## 5. The exact cost of saving two names

[Two savings](stahl-next/two-savings.md) gives **exactly 70 losses** on every ground of size $n\ge8$, with arbitrary nonnegative integral weights and $n-8+W$ intersecting four-families against $1+e(S)$. Equivalently at fold $4q-3$ with extra marks of total mass $w$, it costs exactly 70 missing incidences to use $qn-8+w$ names. Equality uses full stars away from eight unmarked points and one star per mark. The theorem also forces at least 44 individual memberships outside selected ground subsets in a hypothetical single-name saving below 27, yielding further constraints. The proof uses the stated capacity results and a finite exact overlap and purchase checker.

The earlier [shared-transversal matching formula](stahl-next/layers.md) and [minimal six-trace regression](stahl-next/trace-bound.md#minimal-six-trace-obstruction-to-local-orientation-sufficiency) remain separate useful results.

## Verification and edition history

These are research-draft written and computer-assisted arguments. The [verification record](VERIFICATION.md) distinguishes fresh checkers and exact clause replays from the source-reported expensive searches; no complete new Lean certification or independent specialist proof review is claimed. Exact source and certificate identities are in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) and [SHA256SUMS](SHA256SUMS). The prior handoff remains available in the pinned eighth edition; the current handoff is a source-exact mathematical frontier. The [sixth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/b79de8bdd1d6edbeac3f8161dac8633172709dd1/research-drafts/stahl-next) and all earlier commits remain available.

All sibling proof dependencies remain unchanged from the public all-orders edition. See [the dependency guide](stahl-four/README.md) and the separate [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).
