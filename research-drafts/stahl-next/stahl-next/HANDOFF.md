# How much does one fewer color cost?

Research handoff after `45e16736ed` · [Proof index](README.md) · [Earlier size-four manuscript and audit](../stahl-four/README.md) · [Wider marked-coloring program](../README.md)

**My recommendation is to work from both ends.** At rank five, try to settle the first genuinely unresolved local palette problem on twelve points. At rank four, try to beat the 27-loss construction before investing in a proof of its optimality. The last several advances made the search smaller and the lower bound stronger. They give much less evidence for the number 27 than for the usefulness of the reductions.

## What is the mathematical object?

In the Kneser graph $KG(n,k)$ the vertices are the $k$-subsets of $[n]$ and edges mean disjointness. One color is an intersecting family. A multicoloring buys a multiset of these families, and pays one per family. Vertex $S$ needs a specified number of memberships. For fold $kq-r$, with $0\le r<k$, Stahl predicts a cost of $qn-2r$.

The [larger program](../cost.tex) asks how graph structure controls the costs of prescribed local behavior. Here the graph is fixed and highly symmetric. The freedom lies in the required memberships. A point mark at $i$ adds one demand to **every** set through $i$. An incidence loss subtracts one at **one** set, with demands clipped at zero. The disparity in scale between these two operations is central.

Write $e(S)=\sum_{i\in S}e_i$ and $W=\sum_i e_i$. At the normalized fold $d=k-r$, a full star at $i$ pays for a mark exactly. A palette saving one color would have
$$b=n-2r-1+W,\qquad D(S)=d+e(S).$$
The higher folds are included by adding $q-1$ to every point weight. If $c(S)$ counts the palette's memberships, its exact repair cost is
$$\sum_S (D(S)-c(S))_+.$$
Minimizing this over palettes gives the distance to saving one name. Zero is a counterexample to the predicted price. Distance six means any five losses are harmless and some six suffice. We have proved the first of those statements universally at rank four. The second is open.

This formulation explains why marks keep returning. Stripping full stars from a hypothetical uniform counterexample creates a nonuniform demand. Deleting a nearly full star can simplify that demand at the price of a few exceptional sets. **A theorem about robustness supplies the induction hypothesis that an exact-price theorem needs.**

## State of the results

| Question | What the current proof gives | Scope |
|---|---|---|
| [Rank four](four.md#theorem) | Price $qn-2r+W$ survives $\max(5,12-b)$ arbitrary losses, here $b=qn+W-7$ | All $n\ge8$, folds and nonnegative integer marks. SAT-free, computer-assisted |
| [Rank five](five.md#theorems) | Price $qn-6+W$ at fold $5q-3$, and the corresponding formulas for residues 0, 1, 2 | All $n\ge10$ and all marks. Residue 4 remains open |
| [Local palettes](winding.md) | At $2k+2$ points, demand $1+e(S)$ costs $4+W$ for marks on at most two points | Every $k\ge2$, arbitrary mass on that support |
| [Unrestricted rank-four distance](radius-core.md#residue-three) | Universal minimum between **6 and 27**. A strict improvement over 27 reduces to 9–18 points, at most five mark units and twelve names | Base demand one. The bounds on order, mass and names are simultaneous upper bounds, not a Cartesian search prescription |
| [Sharp restricted distance](triangle-radius.md) | Exactly 27 from order ten onward | Unmarked. Every class either has a point missing at most three members, or lies in a triple-majority class |
| [All ranks](robustness.md) | Finite eventual polynomial description of the distance. [Leading coefficient](radius-core.md) reduces to rank $r+1$ | The smaller-trace constraints in the marked problem are essential to the lifting argument |

**Read the rank-five frontier as a first-failure statement.** If residue four fails, the least failing order is between 12 and 40. The last line of [five.txt](five.txt) gives one sufficient $Q$ per order. At that order test the uniform price $Qn-8$ at fold $5Q-4$. A saving at a smaller $q$ propagates to $Q$ by adding natural layers. For example the tests at 12 and 40 are respectively fold 31 at price 76 and fold 11 at price 112. These are sufficient tests jointly. Eliminating 41 and 42 as *first* failures does not establish unconditional prices there while smaller orders remain open.

## What actually changed the proofs

### A failed global count can still tell us what to delete

Summing demands and using a bound on each class charges a membership at an already full vertex just as much as a membership at a short vertex. This is the main weakness of pure capacity arguments. But near the capacity limit many classes must have a particular structure. That information can be worth more than the numerical bound.

At rank five, double demand, the decisive step was to distinguish Hilton–Milner classes from two kinds of classes with four transversal pairs. A transversal pair meets every member. In a maximal family it forces every extension of the pair. Count how many classes of each kind must be present, then choose **a subcollection** to remove. A center used twice, a center at a mark and a center outside the marks have different effects. Keep their signed surpluses until after the removals.

In [batch deletion](five.md#batch-deletion), ten points carry 126 complementary pairs. Fewer than 126 local losses leave an intact pair, which bounds the sum of the ten smallest surpluses. Together with the total sum this forces at least eleven nonpositive entries. These yield a smaller marked problem. Removing all available classes can overspend the loss allowance. The quantifiers matter here. For every possible profile there must exist a choice of removals for which **every** resulting child is impossible.

### The location of an exception matters more than its count

One hundred missing sets through the same pair can disappear from a stable Kneser graph by making that pair consecutive. A handful of unrelated holes may require genuine work. This is why the recursion tracks pairs, triples, quadruples and isolated losses separately. The [five-loss cycle lemma](four.md#five-arbitrary-four-sets-after-three-short-prescriptions) extends any three-edge linear forest to hit five more four-sets. Its finite part enumerates how the remaining sets can meet the forest, independently of the ambient order.

The [winding argument](winding.md) illustrates a different way to escape enumeration. Without a rainbow Johnson triangle, the color map lifts to a tree. Two disjoint sets moving through exchanges cannot swap their lifted positions consistently with zero winding on elementary loops. The useful invariant is the behavior of two moving sets. A table of allowed colors on one fixed neighborhood obscured it.

### Preserve the information that the extremal comparison wants to throw away

The transversal pairs form a graph. Independent sets in that graph have to be covered by the exceptional parts of classes. An affine lower bound on their number per edge can be proved by cloning to clique unions. The unconstrained comparison forgets that a few centers already cover every edge. [Pinned pricing](radius-core.md#retaining-an-independent-set-in-the-price-calculation) preserves the resulting independent subset while cloning outside it. It brought order 19 down to nine profiles and later closed several smaller marked cases in the five-loss theorem.

[Endpoint deletion](endpoints.md) finished those nine by using the same degree twice. High degree limits the support of the independent members in a unique-pair class. Low degree leaves many independent triples that extend through the endpoint. Either extreme costs something. This is a reusable tactic whenever two relaxations prefer incompatible extremizers.

At rank five the corresponding incompatibility is visible at marked sets. A pair joining a mark to an unmarked neighbor forces many incidences, some beyond demand. [Simultaneous crossing prices](five.md#several-simultaneous-unit-marks) charge excess on sets containing exactly one mark, correct for multiple pairs belonging to one class, and allow for losses from stripping marked centers. The one-mark result alone still left both orders open. Several distinct unit marks have the same maximum weight as a single unit mark and therefore the same fold parameter.

## Critique and next experiments

### Rank five — get a theorem at the low end

Double demand gave us enough leverage to force many nearly centered classes. At single demand the same size estimates leave far more freedom. At high orders a marked pair still forces enough extensions to price their overlap. At small orders the exact colors forbidden by a complement can be more informative than their total number.

**Start with three marked points at order 12.** With two marks the unmarked ground still contains complementary five-sets. With three it has only nine points, so all its five-sets intersect. A coloring on that slice alone can be constant. This is a concrete reason the winding proof stops where it does. Trying to prove another rainbow statement using only that slice discards the very disjointness one needs.

Instead index the slices by which of the three marks a set uses. Fix disjoint mark patterns and record which palettes must avoid each other across complementary unmarked traces. First try to construct an assignment satisfying these local restrictions at one name below price. If it exists, identify which cross-slice consistency condition it violates. A useful output would be a small incompatible collection of palette unions that works for arbitrary positive masses on the three marks. Even success on this support leaves larger supports to handle.

At the high end, inspect all residual tuples at 39 and 40 before changing the price search. The current output retains only their largest sufficient fold. In particular $Q=3$ permits a double mark. On a set meeting only that mark the demand is three. Reusing the unit-mark excess threshold of two would be invalid. Try a separate charge by mark multiplicity and a second charge on sets meeting two marks. Require an explicit accounting of shared incidences before adding inequalities.

### Robustness — try to break 27

On ten points take three disjoint triples and a spare point. Each class takes sets containing two or more points of its triple. Exactly $3^3=27$ four-sets are missed, one choice from each triple plus the spare. Full stars extend this example. It is easy to remember and easy to overinterpret. The restricted proof depends on distinct centers and a matching that pays for at most three exceptions per centered class. Nothing so far implies that unrestricted optimizers have that form.

I would run two complementary tests.

1. Seek a palette costing at most 26 on the smallest surviving orders. Use the [weight table](radius-core.md#residue-three) with its last column removed by [endpoints.md](endpoints.md). Include marks and classes of diversity at least four. A candidate should report the actual families and the full deficit histogram. Recheck pairwise intersection and the positive-part sum independently. A witness immediately changes the target, even before proving optimality.
2. On the proof side, study the first failure of the [matching argument](triangle-radius.md#the-matching-argument). For each exceptional set, list the center-containing sets it forbids by disjointness. Look for small groups with fewer distinct replacements than exceptions. Decide whether such a group can coexist with the other classes and their required cover. A failed matching alone is only a failure of this lower bound.

The universal bound of six and the example at 27 are still far apart. Cutting one more order from the top is useful only insofar as it simplifies the remaining structures. A classification of how exceptions can share the same forbidden sets would have wider value.

## Verification and publication boundary

The arguments here combine written combinatorics, external extremal theorems and exact Python checks. [Batch.lean](Batch.lean) verifies the surplus and trimming implication from two numerical hypotheses for every rank. It does not prove the complementary-pair premise, the extremal estimates, the finite recursions or the coloring theorems end to end. SAT-free means that these proofs do not depend on the older Boolean refutations. It does not imply that the calculations are formalized. The [earlier audit](../stahl-four/README.md) has a separate scope.

From this directory with the repository toolchain on PATH, replay the following. Keep Python assertions enabled. The two comparisons should be silent on success.

```bash
set -eo pipefail
leancap-run python3 four.py | diff - four.txt
leancap-run python3 five.py | diff - five.txt
for script in neighborhoods.py check_radius.py radius_core.py pinned.py endpoints.py triangle_radius.py
do
  leancap-run python3 "$script"
done
lean Batch.lean
```

The nine lines from `pinned.py` are intermediate survivors. The nine positive margins from `endpoints.py` eliminate them. The order-19 column in `radius_core.py` is likewise an intermediate bound. Keep those stages distinct when reporting a replay.

For a publication pass I would first separate the proof of each structural lemma from its numerical interface. Audit the allowed equality cases in the cross-intersection bounds, the direction of rounding in every price bound, and the distinction between a repeated membership and two different colors. A particularly useful independent check would reconstruct the list of residual states before each elimination. Comparing only the final maximum fold can miss a skipped support. The [research index](README.md) should stay the entry point for current proofs as the frontier moves.
