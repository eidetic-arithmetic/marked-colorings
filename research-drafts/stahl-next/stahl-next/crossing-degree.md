# Charging an ordinary edge at the marked triples

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimal improvement below 27](two-loss.md#theorem) with one
unit mark, the removal of the ordinary Hilton–Milner centers and
their classes leaves **at most thirteen points**. This works with
or without the smaller-trace constraints.

The [previous layer count](pair-layers.md#result) leaves fourteen
to exclude. Let $x$ be the mark and $u=13$ the number of ordinary
points left. The eight remaining classes have loss at most 29.
For each take the pairs among these fourteen points that meet
every member of the **original** class. The [retained bounds](retained-pairs.md#theorem)
give both the capacities and forced memberships.

The count below using a limit of two roles at the mark is for
$n\le18$. For the full range through 20, use the same argument
without this limit as in the [extended replay](Marked-Radius-Audit.md#retained-profiles-with-at-most-29-losses).

## Which edges may repeat?

No pair is repeated. Two classes on a common ordinary pair can
be dropped with both endpoints. Neither accepts a smaller trace
on the remaining points, since such a trace has an extension
avoiding both endpoints. A repeated pair through $x$ allows
[erasure](layers.md#erasing-a-mark-without-increasing-any-loss)
of the only mark, leaving no smaller-trace requirements. Both
operations contradict minimality on the original ground.

Let $C_i$ be the ordinary neighbors of $x$ in class $i$. These
sets are disjoint. Write $g_i=|C_i|$, $C=\bigcup C_i$, $c=|C|$
and $h=\max g_i$. If $g_i>1$ and its graph is a star, no two
points of $C_i$ can be adjacent in the ordinary graph. Indeed
all original members of that class missing $x$ contain both
points and have demand one. They would all be supplied by the
class giving the edge. Replacing by a star at $x$ and consuming
the mark would suffice. If its graph is a triangle the only
ordinary pair inside $C_i$ already belongs to that class. Thus
**every ordinary edge from a class with $g_i=0$ having both ends
in $C$ runs between different groups**.

## Extra forced memberships

Let $G$ be the ordinary graph, $e$ its edge count, $d_v$ its
degrees and $I$ its independent four-set count. Call a class
crossing if $g_i>0$ and let $a$ be the number of ordinary edges
of crossing classes. For $s$ the sum of the $c$ smallest degrees
in $G$, put
$$
 b=\sum_{i<j<k}g_i g_j g_k,\qquad
 \rho=\left(\min\{(u-2)/2,c-h\}-1\right)_+ .
$$
The excess on sets containing the mark is at least
$$
 b+\left\lceil\rho(s-2a)_+\right\rceil.
$$

Indeed the crossing classes alone give exactly $b$ excess by
their forced pairs. A triple using at least two distinct groups
already has two payments. Every other class forced there gives
one additional unit of excess. Consider an edge of such another
class with one endpoint in $C$ and the other outside. At least
$c-h$ choices of the third point give two groups. For an edge
with both endpoints in $C$, all $u-2$ choices work.

For one noncrossing class let $l$ count its edges touching $C$.
Any two of these edges have at most one triple in common, so
the count over edges overstates the contribution of the class
by at most $\binom l2\le l$ since $l\le3$. This costs at most one
per incidence in $C$. There are at least $s-2a$ such incidences in
noncrossing classes in total. This proves the bound.

## A degree bound for independent four-sets

For any graph on $u$ points and any $p\ge0$ let $B(r,p)$ be the
minimum of $12I_3+p|E|$ on $r$ points, computed on unions of cliques
by [cloning](neighborhood-price.md#an-edge-price-with-common-neighbor-bounds).
Put
$$
 L(d)=B(u-1-d,p)+p\binom{d+1}2 .
$$
Then
$$
 48I\ge\sum_v L(d_v)-pue .
$$

To see this take $H_v$ on the nonneighbors of $v$ other than
itself. Each independent four-set contributes four to
$\sum_v I_3(H_v)$. An edge $ij$ belongs to
$u-d_i-d_j+|N(i)\cap N(j)|$ such graphs. Summing the common
neighbor term counts each triangle three times, at most
$\sum_v\binom{d_v}2$. Hence $\sum_v |E(H_v)|\le ue-\sum_v
\binom{d_v+1}2$, as needed.

For $p=0,4,\ldots,96$ the checker verifies convexity of the
integer table $L$ at $u=13$. For a given $s$ balance the first
$c$ degrees and the last $u-c$ degrees separately, with sums $s$
and $2e-s$. Try all $s$ between $\max(0,2e-(u-c)(u-1))$ and
$\lfloor 2ec/u\rfloor$. This gives a lower bound on $I$ for
each value used in the marked excess bound.

## Combining the two estimates

Use the [same layer calculation](pair-layers.md#how-far-can-the-pairs-cover)
with this extra marked excess bound. Take the maximum of the
marked bounds. Add the positive part of $I+F-\binom u4$, where
$F$ counts all ordinary forced memberships. The sum must fit
under the sum of class capacities minus $\binom u4+2\binom u3-29$.

[The program](crossing_degree.py) enumerates multisets of the
ordinary and crossing pair counts, keeping stars and triangles
distinct. The single possible four-leaf star is centered at $x$.
Count it in the [limit of two](pair-layers.md#center-counts) for
stars with at least three leaves at $x$.

| Four-leaf stars | Passing the earlier layer inequalities with distinct pairs | Passing also at some $s$ | After applying the ordinary graph bound again |
|---|---|---|---|
| 0 | 193 | 0 | 0 |
| 1 | 1,056 | 87 | 60 |

For each ordinary type list take the largest remaining upper bound
on $I$. The 23 [direct graph tests](pair-layers.md#the-remaining-marked-graphs)
visit 110,204 prefixes and all fail. This proves the theorem.

Run `leancap-run bash replay-crossing.sh` in this folder.
