# Two mark units suffice for the loss problem

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

If loss below 27 is possible for intersecting four-families, it is
possible on **12 to 20 points with at most two mark units**, at most
one unit at 20. As in the [center reduction](center-loss.md#theorem),
one can require the new vector to fit below the original vector under
an injection and the loss to be no larger. Thus three units can be
excluded also in the [constrained problem](radius-core.md#residue-three).

Use the same minimality convention, minimizing loss, then order, then
mass. Only $W=3$ remains to exclude and it requires $12\le n\le18$.
Write $d(S)=1+e(S)$. All classes are maximal nonstars. There are
$n-4$ classes, and the loss is at most 26.

For the version with smaller-trace constraints minimize within the
constrained problem. The [order reduction](radius-core.md#residue-three)
and the unrestricted bounds through eleven still apply. Here is why
the [center reduction](center-loss.md#theorem) also applies. A
Hilton–Milner color at $x$ accepts no smaller trace missing $x$.
Thus deleting the point with its classes preserves all constraints
on the retained traces. In the one-exception repair, a color taking
$E$ can lose acceptance only of a trace $T$ disjoint from $E$ and
containing $x$. Indeed if $x$ were missing, $T$ would have an
extension missing both $x$ and $E$, contradicting eligibility for
repair. Every such lost acceptance is gained by the new full star
at $x$ since the original Hilton–Milner color lacked it. All other
uses of deletions in the size and loss tests need only count the
four-sets. This proves the reduction separately for the two minima.

## What survives deletion?

Remove all ordinary Hilton–Milner centers and their classes. These
centers are distinct and every loss avoids them. The [four-center argument](center-loss.md#restricting-the-other-classes)
limits the increase in loss to three, so we cannot reach nine
points. The same calculation below excludes every $m\ge15$ up
to eighteen in the [updated comparison](radius_core.py).

Write $m$ for the number of points left. At most $j\le3$ Hilton–Milner
classes remain, all at marks, with centers fitting under their
weights. Their exceptions remain intact. In fact an exception $E$ at
$x$ contains at least two ordinary points. Each belongs to a set
$E-v+x$ with $v$ another ordinary point of $E$, which suffers a loss
by the [neighbor inequality](center-loss.md#a-forced-loss-at-each-neighbor).
So no such point is a removed center.

Write $k=m-4-j$ for the number of other classes, called regular here.
The [restriction lemma](nonstar-ten.md#restriction-while-preserving-diversity)
allows completion of each regular restriction, independently, to a
maximal family of diversity at least two. The respective size bounds are
$$
 M=\binom{m-1}{3}-\binom{m-5}{3}+1,\qquad K=3\binom{m-3}{2}+m-3.
$$
The loss is at most 29. For compatibility with the original
small-instance counts use the slightly larger allowance
$\max(29,41-m)$. The sum of shortfalls from $K$ of the **actual**
regular restrictions, plus the number of memberships in excess of
demand, is at most
$$
 s=jM+kK-\binom m4-3\binom{m-1}3+\max(29,41-m) .
$$

| $m$ | $j=0$ | $j=1$ | $j=2$ | $j=3$ | Gap $g$ |
|---|---|---|---|---|---|
| 9 | −7 | −5 | −3 | −1 | |
| 10 | −11 | −6 | −1 | 4 | 3 |
| 11 | −16 | −7 | 2 | 11 | 6 |
| 12 | −25 | −11 | 3 | 17 | 10 |
| 13 | −41 | −21 | −1 | 19 | 15 |
| 14 | −70 | −43 | −16 | 11 | 21 |
| 15 | −118 | −83 | −48 | −13 | |

## Recognizing a transversal before restriction

**Lemma.** Let an intersecting four-family on any larger ground
restrict on $m$ points to a subfamily of a maximal family $B$. If
fewer than $\binom{m-6}2$ members of $B$ are missing from the
restriction, every pair transversal of $B$ is a transversal of the
original family.

Indeed a witness avoiding that pair would forbid all its extensions
by two points avoiding the witness. All these extensions belong to
$B$ by maximality.

For the displayed gaps, a regular class of shortfall less than $g$
has a completion with **three** pair transversals. Here are details
of the small check in [three_loss.py](three_loss.py). We have
$K-g+1>13m-69$, so [Frankl–Wang, Theorem 1.9](https://arxiv.org/pdf/2605.08603#page=3)
forces at least one pair. As in the [closed-link enumeration](eleven.md#all-large-nonstars),
put in every set through the pair. The two triple links are mutual
families of hitting triples. Grow the smaller link by closure, keeping
the larger of size at least
$\lceil(K-g+1-\binom{m-2}2)/2\rceil$. At the five successive orders
the enumeration visits 313, 164, 91, 85 and 81 closed states, with
four link pairs in the required size range $[K-g+1,K]$ at each
order. Each gives exactly three transversal pairs by direct counting.

As $g\le\binom{m-6}2$, all three pairs survive in the original
family by the lemma. Hence **all** their extensions in the restricted
ground belong even to the actual restriction, by original maximality.
The [pair structure](../stahl-four/pair-prices.tex) gives either a
triangle or three edges from one point to three leaves. Since $s<2g$,
at most one regular class can fail this test.

## What a pair inside five points forces

For each remaining Hilton–Milner class take the block $X=E+x$
consisting of its exception and center. With $P(S)$ the original
palette at $S$ we have
$$
 S\subset X,\ |S|=4\quad\Longrightarrow\quad
 P(S)\subseteq P(E),\qquad |P(E)|\le d(E).
$$
This is the [one-exception inclusion](center-loss.md#a-forced-loss-at-each-neighbor).
It has two uses.

* At every site $S$ replace $d(S)$ by its minimum with all $d(E)$
  from blocks containing $S$. The actual excess is unchanged since
  the actual multiplicity is bounded by each of these extra caps.
* If any one of the three pairs is in $X$, extend it inside $X$.
  Its class **must contain $E$**. This requires $E$ to meet all
  three pairs. The number of such required colors, including the
  marked Hilton–Milner classes containing $E$, cannot exceed the
  reduced cap at $E$.

## Counting unavoidable overlap

The following is an exhaustive finite check of these necessary
conditions. First place the $j$ centers at marks with their permitted
multiplicities. Choose their exceptions successively. Two ordinary
points with identical previous memberships are interchangeable, so
take an initial segment of each such cell. Check the palette inclusion
and upper bound on the placed classes alone. These persist after
omitting any set of colors. For the final relabeling, permute equal
marks and classes respecting the centers, and sort the column vectors
of ordinary points in the incidence matrix of the exceptions. This
is the generator in [three_loss.py](three_loss.py).

In [three_loss.cpp](three_loss.cpp) subtract the marked Hilton–Milner
classes from the reduced caps. Try $k$ regular classes with three
pairs, or $k-1$ after reserving $g$ of the budget for one omitted
class. For every triangle or three-edge star use as forced members
all its pair extensions and every required exception. Its cost is
the number of these members at sites with zero remaining demand.
Subtract one on its members, clipping at zero. Such costs only
increase on extending the prefix. With $l$ positions and budget $b$
left we may choose a next class with cost at most $\lfloor b/l\rfloor$,
since the sum of present costs cannot exceed the eventual excess.
Retain all choices with cost at most $b$ for later positions, allowing
repetitions. Reject a required exception with no demand left. This
test is valid even after previous forced payments at this site since
all those payments are genuine. Within runs of ordinary points still
interchangeable, put the center first, then leaves, then unused
points. Refine the runs by these roles. All unchosen parts of the
classes can be permuted along with the points.

| $m$ | Marked configurations | Prefixes with one position left | Complete lists of forced members |
|---|---|---|---|
| 10 | 251 | 19,967 | 64 |
| 11 | 352 | 22,026 | 0 |
| 12 | 378 | 28 | 0 |
| 13 | 343 | 0 | 0 |
| 14 | 346 | 0 | 0 |

## Finishing the ten-point lists

Complete the selected regular restrictions to maximal families.
Each addition reduces shortfall by one and increases excess by at
most one, even with the reduced caps. A triangle has no choices.
For a star at $u$ with three leaves $B$, the members missing $u$
are $B+y$ for $y$ in a nonempty set $J$ outside $B+u$. With one
such member there would be a fourth pair. The additional members
through $u$ have the form $u+T$ for triples $T$ avoiding $B$ and
containing $J$, by maximality. Thus $|J|$ is two, three or $m-4$,
since at size at least four we can include all $B+y$.

Try every such completion containing the required exceptions. For
each class charge $K$ minus the forced size minus the number of
newly useful additions. This accounts for all remaining shortfall
and excess of the selected classes. If one class was omitted and
budget $b$ remains after reserving $g$, this class must serve at
least $K-g-b$ sites still in need. Greedily match disjoint pairs
of such sites in increasing bit-mask order. The omitted color misses
at least one endpoint per matched edge. All 60 last-color tests
fail and no completed list with all classes fits. This proves the
theorem.

## Replay

Run `leancap-run bash replay-three.sh` from this folder. The computation
uses Python's standard library and a C++17 compiler. The earlier
size and loss bounds are linked above.
