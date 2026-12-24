# Marked losses and higher uniformity — research draft

Public research-draft snapshot of the continuation of Jason Gray's marked-coloring program, 23–24 December 2026 (fifth edition, adding sharp finite distances, a shared-transversal price formula, and a three-mark regression). The source notes and computations are preserved exactly from the pinned research revision. This is an additional draft, not a replacement of the earlier [all-orders size-four manuscript](../stahl-four-all-orders/README.md) or its [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).

[Original continuation guide](stahl-next/README.md) · [Research handoff](stahl-next/HANDOFF.md) · [Four-subset theorem](stahl-next/four.md) · [Five-subset theorem and frontier](stahl-next/five.md) · [Distance to a cheaper cover](stahl-next/robustness.md) · [Local palette theorem](stahl-next/neighborhoods.md) · [Verification](VERIFICATION.md) · [Source and checksum manifest](SOURCE-BLOBS.tsv)

## 1. Every four-subset fold with arbitrary marked losses

The earlier full affine size-four price is strengthened. For $n\ge8$, $q\ge1$, $0\le r<4$ and arbitrary nonnegative integer point marks $e_i$, write $E=\sum_i e_i$, $b=qn+E-7$, $h(b)=\max(5,12-b)$. Start with demand $4q-r+e(S)$ on four-sets and remove any multiset of at most $h(b)$ incidences, clipping at zero. The minimum palette remains

$$qn-2r+E.$$

Thus the cover survives **five arbitrary incidence losses at every order and fold**, and more at small palette sizes. The new combinatorial reduction and exact integer enumeration do not need the earlier SAT refutations. The [source proof](stahl-next/four.md) gives the cycle and matching reductions, variable tolerance, a new five-loss cycle extension lemma, capacity estimates, dual prices, retained independent sets and two-view restoration count. The source includes its exact Python checker and original output.

## 2. Size five: residue three closed at every order

The [double-demand theorem](stahl-next/five.md#theorems) now proves for **every** $n\ge10$ and positive integer $q$,

$$\chi_{5q-3}(KG(n,5))=qn-6.$$

It also obtains the affine price with arbitrary nonnegative integer point marks. Two-name descent gives all smaller residues $0,1,2$. The decisive new argument is [simultaneous center deletion](stahl-next/five.md#batch-deletion): choose several exceptional intersecting classes jointly and trim the residual marks while decreasing the ground order. The independently replayed [exact checker](stahl-next/five.py) eliminates the ten previously unresolved tests without SAT. Its residue-three table is empty. Residue four alone remains open at size five; possible **first** failures occur at orders 12–40. No unconditional conclusion at a later order follows merely from exclusion of a first failure there.

[Batch.lean](stahl-next/Batch.lean) contains a Lean proof of the all-rank integer surplus and pointwise trimming lemma, assuming the total surplus identity and complementary-pair inequality. It does not formalize the incidence counting, extremal bounds or recursion. The original source reports a Lean replay; this public edition copies it exactly, without independently rerunning Lean here.

[First public snapshot](https://github.com/eidetic-arithmetic/marked-colorings/tree/33c2bdd7d7e14c64e136798fcd4fd7db4ea58ca2/research-drafts/stahl-next) remains available. The [second edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/ebf55dabcc3c9766d1f227f15d34d8f1fa500fd3/research-drafts/stahl-next), pinned to Math `b6bdffb0f13657ca668bdb71f3e35d6654f0da00`, remains available too.

[Local palettes](stahl-next/neighborhoods.md) in particular prove the base-one affine price on twelve points, $4+\sum_i e_i$, for arbitrary integral point weights supported on at most two points. This eliminates those support patterns even with unbounded marks, but not all marked demands at that order.

## 3. A general distance-to-saving theorem

The [finite-template theorem](stahl-next/robustness.md) describes the minimum arbitrary incidence losses required to save one name at fixed set size $k$ and residue $r$, uniformly over unbounded nonnegative point marks. It reduces the large-order problem to finitely many integer-valued polynomials with bounded weight tests and also gives finite recognition of prescribed loss patterns up to its stated polynomial budget. For residue one it supplies an eventual exact formula; for residue two it proves the sharp leading coefficient $9$ in front of $\binom n{k-3}$. The rank-four base-one distance remains open: its universal minimum is between 6 and 27.

[Winding proof](stahl-next/winding.md) gives the Johnson palette obstruction in every rank. [Triangle radius](stahl-next/triangle-radius.md) proves the exact restricted 27-loss threshold and sharper upper bound. [Radius core](stahl-next/radius-core.md) reduces the leading-coefficient optimization to one fixed rank and retains independent sets during cloning and compresses the rank-four distance; [endpoint deletion](stahl-next/endpoints.md) excludes all nine remaining profiles at order 19. Before the fifth-edition nine-point exclusion, a strict improvement over 27 reduced to orders 9–18, at most five mark units and twelve names. These are simultaneous upper bounds, not independent Cartesian parameters. The fifth edition excludes order nine at all marks and settles order ten unmarked, but not all remaining orders.

## 4. Sharp finite distances at nine and ten points

[The cost of sharing a triple](stahl-next/six.md) retains the earlier sharp 27-loss results under three separate structural hypotheses and now proves the following **without class restrictions** at the specified ground orders:

- Nine points with no marks: two intersecting families of four-sets miss at least **30**, attained by strict majorities of disjoint groups of sizes three and five with one spare point.
- Nine points with arbitrary nonnegative integral point marks of total mass $W$: $2+W$ colors miss at least **27** demanded incidences.
- Ten unmarked points: three intersecting families of four-sets miss at least **27**, sharply. The two previously constructed equality geometries attain the bound, but an unrestricted classification of equality is not claimed.

The new proofs combine exact finite orbit/flow, three-layer and simultaneous trace calculations with the stated Hilton–Milner, Kruskal–Katona and Frankl–Wang inputs. For the nine-point unmarked proof the original certificate records 530 orbit representatives and 74,906,915 pairs; for the ten-point theorem it excludes single-pair as well as multi-pair maximal classes before applying the covering-number-three capacity bound. The [replay script](stahl-next/replay27.sh) retains the entire finite chain. See [verification](VERIFICATION.md) for which computations have been independently replayed in this edition.

The global rank-four base-one minimum is still only bounded between 6 and 27: a strict improvement over 27 now reduces to **positive mark mass at order ten or remaining orders 11–18** in the previously established finite range. The [heuristic search](stahl-next/seek27.cpp) remains heuristic and does not settle the higher orders.

## 5. Shared-transversal exact prices and a three-mark regression

[Shared transversals](stahl-next/layers.md) evaluates the minimum uncovered demand when interchangeable independent sets serve vertices of a bipartite conflict graph: the exact value is a sum of matching sizes on reversed demand layers, plus demand above the number of colors. It also gives a sufficient condition to erase a mark without increasing any individual loss, and a fixed-outer-data example at ten points whose exact price rises from a one-color lower estimate of 15 to 37. The allocation among different color-eligibility sets and the global marked ten-point problem remain open.

[Three marks and complementary traces](stahl-next/trace-bound.md) now includes an exact minimal six-trace regression: every local eight-point orientation test passes, but globally forced palette equalities connect disjoint traces. Its graph-closure rejection condition is necessary, not sufficient. The three-mark price and size-five residue four remain open.

The [fourth edition](https://github.com/eidetic-arithmetic/marked-colorings/tree/460285dbdd435d64e7993776c58b72a7761307eb/research-drafts/stahl-next) is retained at its original commit. The older public handoff points to an earlier snapshot; the live continuation guide reflects these results.

## Verification and status

Fresh finite checks and their exact scope are recorded in [Verification](VERIFICATION.md). The earlier six deterministic Python scripts passed independently with assertions enabled; see [fourth-edition output](REPLAY-FOURTH.txt). The fifth-edition computation record is separate in [REPLAY-FIFTH.txt](REPLAY-FIFTH.txt). The new combinatorial proof remains a research draft; neither the earlier independent size-four audit nor the arithmetic Lean lemma proves the whole size-five theorem. The source handoff refers to the wider private program's `cost.tex`; the corresponding public research program begins at the [repository guide](../../README.md).

All dependency source copies are the same Git blobs as the public all-orders edition; they are included at the original relative paths to make the continuation runnable. See [the dependency guide](stahl-four/README.md) for the full prior package and proof-status boundary.
