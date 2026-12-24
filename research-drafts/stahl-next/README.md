# Marked losses and higher uniformity — research draft

Public research-draft snapshot of the continuation of Jason Gray's marked-coloring program, 23–24 December 2026 (fourth edition, adding restricted sharp-distance results and equality classifications). The source notes and computations are preserved exactly from the pinned research revision. This is an additional draft, not a replacement of the earlier [all-orders size-four manuscript](../stahl-four-all-orders/README.md) or its [independent audit](../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md).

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

[Winding proof](stahl-next/winding.md) gives the Johnson palette obstruction in every rank. [Triangle radius](stahl-next/triangle-radius.md) proves the exact restricted 27-loss threshold and sharper upper bound. [Radius core](stahl-next/radius-core.md) reduces the leading-coefficient optimization to one fixed rank and retains independent sets during cloning and compresses the rank-four distance; [endpoint deletion](stahl-next/endpoints.md) excludes all nine remaining profiles at order 19. A strict improvement over 27 therefore reduces to orders 9–18, at most five mark units and twelve names. These are simultaneous upper bounds, not independent Cartesian parameters. The 27 threshold remains exact only in the stated restricted setting.

## 4. Sharp 27 losses under three separate structural hypotheses

[The cost of sharing a triple](stahl-next/six.md) establishes the sharp unmarked 27-loss bound for the rank-four base-one problem under each of three separately sufficient hypotheses: a mixture of triple-majority classes and classes of diversity at most eight; three mutually intersecting transversal pairs in each class (no bound on diversity); or one triple-majority class on ten points with both other classes unrestricted. These hypotheses cannot be mixed across theorems. At ten points the third result also classifies equality into two geometries, one of which has no point common to every missed set. An unrestricted improvement would therefore have to evade the relevant structural conditions.

The [heuristic search](stahl-next/seek27.cpp) covered 88 bounded marked profiles from both empty and majority initial palettes and did not find a strict improvement; it is not an exclusion proof. The unrestricted sharp threshold remains between 6 and 27, and size five's residue four remains open. A separate [three-mark orientation obstruction](stahl-next/trace-bound.md) supplies a necessary condition at arbitrary mark masses, not a price theorem.

## Verification and status

Fresh finite checks and their exact scope are recorded in [Verification](VERIFICATION.md). The six new deterministic Python scripts passed independently with assertions enabled; see [fourth-edition output](REPLAY-FOURTH.txt). The new combinatorial proof remains a research draft; neither the earlier independent size-four audit nor the arithmetic Lean lemma proves the whole size-five theorem. The source handoff refers to the wider private program's `cost.tex`; the corresponding public research program begins at the [repository guide](../../README.md).

All dependency source copies are the same Git blobs as the public all-orders edition; they are included at the original relative paths to make the continuation runnable. See [the dependency guide](stahl-four/README.md) for the full prior package and proof-status boundary.
