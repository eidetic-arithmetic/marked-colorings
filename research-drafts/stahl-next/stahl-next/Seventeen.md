# Seventeen points in every fold

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For every $q\ge1$ and $0\le r\le4$,
$$
                   \chi_{5q-r}(KG(17,5))=17q-2r.
$$
Giving each five-set $S$ additional demand $e(S)=\sum_{i\in S}e_i$
for nonnegative integers $e_i$ increases this price by exactly
$W=\sum_i e_i$. In particular the ordinary marked price is $9+W$,
and the unmarked sixth and eleventh folds cost 26 and 43.

More generally in a minimum-mass first failure on $17\le n\le25$,
every deficient four-set with no five-extension choice leaves at
least **fourteen** points after the singleton deletion.

## What the prescriptions must do

Use the [first-failure reduction](five.md#normalization-and-capacities).
The [results through sixteen](Five-Lift-Parity.md#theorem) leave
only $r=4$ at seventeen. For the stronger assertion take a
minimum-mass saving at a first failure anywhere in the stated
interval. Its point weights are units with at most one double
by [the weight bounds](five.md#theorems). Enlarge the nonstar
families to maximal intersecting families.

By [the joint conflict bound](Upper-25-Five.md#theorem) there is
a four-set $X$ for which exactly $e(X)$ families have no site
disjoint from $X$, and no other family contains five extensions of
$X$. Fix any such $X$. On its complement take the cores of the
nonempty restrictions, the intersections of all members in each
restriction. By maximality these cores list exactly the tips of
the extensions of $X$ in the corresponding families. There is
[a core of size four](Upper-25-Deficient.md#theorem) and there are
[at least four cores of size at least two](Upper-25-Three-Rows.md#theorem).

Apply [singleton deletion](Upper-25-Quartic.md#result). Write
$l$ for the remaining order, $a$ for the remaining mass, $T$ for
the list of sizes of the $t$ surviving nonsingleton prescriptions
and $z$ for the number of other names. A prescription serves only
sites containing it. The facts we need are
$$
 \begin{gathered}
  13\le l\le n-4,\qquad 2\le a\le6,\qquad
  4\le t\le a+3,\qquad z=l-5+a-t,\\
  \deg(y)\ge1+e_y\quad\text{at every remaining point}.
 \end{gathered}
$$
Here and below $e$ denotes the surviving weights. The upper bounds
on $a,t$ use the [four reserved names](Upper-25-Quartic-Budget.md#result)
and [payment before counting overlaps](Upper-25-Overlap.md#result).

## A matching with reserved marks

Suppose $l=13$. Apply the numerical tests below. Only $z=6,7$
will need attention. Reserve units of weight of total $p=z-4$,
allowing a choice of one unit from a double mark. We will arrange
that the $z$ names without prescriptions must meet demand one
plus the reserved weights on one of these systems of sites.

* For three distinct reserved marks, pair two together and take
  the third as a free point. Pair the ten other points. Use sites
  taking at most one point from each pair. The
  [three-column price](Upper-25-Three-Columns.md#theorem) is eight.
* For two distinct reserved marks $x,y$, choose a third point
  $u$ and pair the remaining ten. Forbid taking both endpoints
  of any pair and forbid taking $u$ with $x$ or $y$.
  The [two-column price](Upper-25-Two-Columns.md#theorem) is $5+p$.
* For a single reserved mark $y$, pair the twelve other points
  and additionally forbid taking $y$ with some $u\ne y$. Use the
  same two-column theorem, with weight zero at the partner of $u$.

In every case $5+p>z$. Thus it suffices to dispose of each
prescription by one of two operations. Pay an unreserved unit
by the prescription if it contains that point, removing both
from consideration. This is valid because the prescription
can supply at most one name and only at sites through the point.
Alternatively make a forbidden pair internal to the prescription,
so it supplies nothing on the retained sites. Any further unreserved
weight can be ignored.

## Exhaustion at thirteen

Run `leancap-run python3 -B upper25_thirteen.py`.
The [checker](upper25_thirteen.py) starts with the
[numerical profiles](upper25_quartic_budget.py) and applies the
paid cycle and four-reserve tests. For $z=5$ use also the
[two-unit price on a cycle](Upper-25-Quartic-Budget.md#two-units-on-thirteen--and-fourteen-cycles)
when a cycle schedule works or when total incidence is $13+a$
and $a\ge3$. The latter case uses the [incidence equality argument](Upper-25-Quartic-Budget.md#an-internal-edge-for-every-prescription-at-equality).
These are all the profiles left and the numbers of patterns tested.

| $a$ | $z$ | $T$ | Units only | One double |
|---:|---:|:---|---:|---:|
| 2 | 6 | 3444 | 8 | 2 |
| 2 | 6 | 4444 | 14 | 3 |
| 3 | 6 | 22444 | 92 | 15 |
| 3 | 6 | 23344 | 264 | 34 |
| 3 | 6 | 23444 | 1,589 | 219 |
| 3 | 6 | 24444 | 3,623 | 509 |
| 3 | 6 | 33334 | 59 | 9 |
| 3 | 6 | 33344 | 958 | 131 |
| 3 | 7 | 4444 | 12 | 2 |
| 4 | 7 | 23444 | 1,410 | 179 |

Distribute the surplus $\sum T-13-a$ above the degree lower
bounds, ordering equal-weight points by their surplus. First
record the marked points and the unmarked points with positive
surplus. For each such point choose as many different prescriptions
as its degree requires, respecting their sizes. The [column
recursion](upper25_deficient.py) sorts the prescriptions by size
and incidence mask after each choice. Every remaining slot has
its own unmarked point of degree one. Thus the enumeration covers
every incidence pattern, allowing redundant copies.

For each pattern choose reserved units and the initial forbidden
pairs as above. Discard any prescriptions already hit. At the
first remaining prescription try a payment or use two still free
points of that prescription as a pair, removing all prescriptions
it hits. Complete unused points in the pairing arbitrarily.
All 7,529 patterns with $z=6$ and 1,603 with $z=7$ admit such
a choice. This excludes $l=13$.

At $n=17$ we have $l\le13$, proving the uniform assertion.
For additional demand put $M=\max e_i$. Adding $M-e_i$ stars at
each point gives uniform demand $5(q+M)-r$, so a saving with the
extra weights would save the same amount there. Adding $e_i$
stars to an optimal unmarked coloring gives equality.
