# The exchanges at an opposite pair with all witnesses

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## At least ninety-six misses

Partially color the five-sets of twelve points with three colors,
different on disjoint sets. Use the two
[active hypotheses](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
That is, at a miss $E$ with a rainbow triangle of exterior labels,
each $E+t$ has a unique color $a_E(t)$ among its colored facets,
and exterior pairs of different such colors are labeled. For each
$z\in E$, all missed exchanges $E-z+t$ have the same $a_E(t)$
if any exist. Other misses may lie in blank six-sets.

Suppose $C,D$ are disjoint misses with unused points $j,k$.
Name the colors $1,2,3$. Assume for both $P=C,D$ and every
$z\in P$ that
$$
                 P-z+j\text{ has color }2,\qquad
                 P-z+k\text{ has color }3 .                    \tag{1}
$$
If **any** exchange between $C,D$ gives a colored site, then
there are at least **96 misses**. If all $C+y$ for $y\in D$ and
$D+x$ for $x\in C$ are nonblank the bound improves to **112**.

This tests the [obstruction involving two inactive misses](Closed-Swaps.md#the-local-obstruction-to-closure).
At a failure of the crossing rule described below, (1) means
that the two indicated witness colors extend to all five choices
of omitted point on each side.

## Witnesses persist after an exchange

Consider a cell $(x,y)\in C\times D$ and the complementary pair
in $C\cup D$
$$
                     E=C-x+y,\qquad F=D-y+x.
$$
If either site is colored it has color 1 by (1) on the opposite
side. Thus at least one is missed. Say a cell is selected if
one site is colored. We claim (1) holds at **both** sites of
every selected cell.

Suppose $E$ is missed and $F$ colored. The sites
$D-y+x,D-y+j,D-y+k$ have colors $1,2,3$.
Thus $E$ is active with $a_E(x),a_E(j),a_E(k)$ equal to
$1,2,3$ respectively. For $t\in D-y$, the site
$E-y+t=C-x+t$ if colored has color 1 by (1). If missed it gives
the same exchange color as $E-y+x=C$ by the second active
hypothesis. Hence $a_E(t)=1$ throughout $F$. The exterior pairs
$t,k$ and $t,j$ for $t\in F$ are therefore labeled, giving (1)
at the **colored** site $F$. This argument works for every
selected cell in either orientation.

At the missed site $E$, (1) already holds on removing $y$.
For $z\in C-x$ suppose $E-z+j$ or $E-z+k$ is missed. Then
$E-z+x=C-z+y$ is colored by the second active hypothesis,
since its exchange color is 1. Hence (1) holds at $C-z+y$
by the colored-site argument applied to $(z,y)$. Removing
$x$ there gives exactly the two required sites, a contradiction.
The active colors at $E+j,E+k$ now give (1) at $E$ as well.

## Counting rectangles

Write $s$ for the number of selected cells. There are $52-s$
misses counting $C,D$ and all exchanges. Every rectangle
$\{x,z\}\times\{y,t\}$ meeting a selected cell yields at least
one further miss among
$$
                  C-x-z+y+t,\qquad D-y-t+x+z .
$$
Indeed these are obtained by another exchange at the selected
pair, where (1) still holds, so neither can use color 2 or 3.
The pairs are distinct and new since the counts from $C$ are
three and two. Thus for $b$ rectangles containing no selected
cell, the total number of misses is at least
$$
                              152-s-b.                           \tag{2}
$$

Direct a selected cell from its row $x$ to its column $y$
when $F=D-y+x$ is colored and oppositely when $E$ is colored.
In the former case $E$ is active so $E+x=C+y$ is nonblank.
Its colored witness must be $C-z+y$ for some $z\in C$, giving
an outgoing edge at $y$. The reverse case is symmetric.
Hence if $s>0$ the directed bipartite graph has a directed
cycle. It has length at least four, and for $s\le5$ its four
cells fill a rectangle. Then $b\le 2\cdot3\cdot10-3^2=51$,
counting rectangles avoiding these rows or these columns.
Equation (2) gives at least 96.

For $s\ge6$ sort the row sizes $r_0\le\cdots\le r_4$.
Rows $i<l$ have at most $5-r_l$ common empty columns, so
$$
                     b\le \sum_{l=0}^4 l\binom{5-r_l}2 .
$$
The 252 possible size vectors give at least 98 in (2) for
$s\ge6$, and at least 112 for $s\ge10$. This last range
applies whenever all ten indicated six-sets are nonblank,
since every row and column then has an outgoing edge.

~~~python
from itertools import combinations_with_replacement
from math import comb
for lower in (6, 10):
    print(min(152 - sum(r) - sum(l*comb(5-a, 2) for l,a in enumerate(r))
              for r in combinations_with_replacement(range(6), 5)
              if sum(r) >= lower))
~~~

## At a failed crossing

In the [active states](Closed-Swaps.md#a-cycle-of-actual-transitions)
take a transversal with representatives $t_1,j,k$ in order of
color. Write the active miss as $A+x$, and the opposite four-set
as $B$. If $B+x$ is missed and so is $A+t_1$, this gives the
opposite pair $C=A+t_1$, $D=B+x$. The colored sites $A+j,A+k$
and $B+j,B+k$ give the required witness colors on removing
$t_1$ and $x$ respectively. The exchange restoring $A+x$ on
the first side gives $B+t_1$ of color 1 on the second, so
$s>0$ automatically.

Consequently below 90 every such failure must have at least
one of the other witness sites in (1) blank or of the wrong
color. This works without a coverage assumption on six-sets
away from the active misses.

## A sharp bound allowing arbitrary inactive palettes

Keep the two active hypotheses. In the graph of disjoint pairs
of **inactive** misses, suppose every edge $C,D$ with a rainbow
witness at both ends, in the sense of the
[local obstruction](Closed-Swaps.md#the-local-obstruction-to-closure),
satisfies the following conditions.

* Both endpoints have degree one in this graph.
* The ten six-sets $C+y,D+x$ with $x\in C$, $y\in D$
  are nonblank.

Then **at least 90 sites are missed**. In particular under
six-set coverage this holds if the inactive graph has maximum
degree one, without requiring all three labels to occur at
each inactive miss. The
[example without private faces](Monochrome-Swaps.md#the-theorem)
still gives equality in this special case.

Suppose fewer than 90 were missed. At a failed crossing as
above the inactive pair has a rainbow witness at both ends
by the [active transition argument](Closed-Swaps.md#a-cycle-of-actual-transitions).
Use the hypotheses of this section on that pair.

To see why (1) is automatic, look at the exterior graph at
$D$. Give vertices $j,k$ colors $2,3$ and the witness $t_1$
color 1, choosing colors from the corresponding extensions
of $D$. Give each remaining vertex any color on its nonblank
extension. Every edge label avoids both endpoint colors.
On a blank pair other than $jk$ the two incident label sets
are equal singletons, since the opposite miss is active and
its two extensions must have the same color.

In particular all edges at $t_1$ are labeled since its label
set contains both 2 and 3. For another vertex $r\in C$, if
$jr$ were blank, both incident label sets would be $\{3\}$.
Then $kr$ could neither be labeled, since $k$ has color 3,
nor blank, since the label set at $k$ contains 2. Likewise
$kr$ cannot be blank. Thus $r$ has color 1, since otherwise
one triangle with $t_1$ and $j$ or $k$ would have distinct
vertex colors and therefore three distinct edge labels.
This forces the two labels required for (1) at $C$. The
other end gives (1) at $D$ by the same calculation. The
exchange bound now contradicts the number of misses.

Thus all swaps and crossings close. Apply
[the cycle and parity proof](Closed-Swaps.md#using-the-parity).
It uses coverage only at the active misses through the
construction of the signed cycle. Odd alternating count gives
90 by the product argument there. For even count erase the
transitions of all active misses by that proof. We may now
apply the [weighted cube argument](Active-Ninety.md#from-the-cube-to-misses)
in full. Here are the hypotheses needed for the substitution.

* The signed chain used for erasure is an even cycle.
* The extensions of each active miss are monochromatic and
  nonblank. On a blank pair they have the same color. This
  gives the comparison at active endpoints in the
  [flag test](Exclusive-Flags.md#which-rows-can-pay-for-a-flag).
  In particular the incidence bit at an active miss can be
  taken from any colored witness in the extension.
* A special vertex in a row implies inactivity since its
  opposite extension is blank. The
  [doubleton-to-singleton transfer](Tricolor-Price.md#averaging-and-the-row-calculation)
  also ends at inactive misses since the opposite palettes
  are disjoint from distinct doubletons and cannot be equal
  nonempty singletons.

The same inequality $18686|M|-6086|G|\ge1663200$ thus holds
for the total and active miss sets $M,G$. This again contradicts
$|M|<90$. No coverage assumption on other six-sets is needed.

## A connectedness test in place of degree one

The sharp bound still holds if the first condition is weakened
as follows. At each indicated edge $C,D$ with unused points $j,k$,
consider all inactive misses disjoint from $D$, recording their
omitted pairs in $C\cup\{j,k\}$. Require

* no recorded pair other than $jk$ meets $\{j,k\}$,
* the graph on $C$ of **unrecorded** pairs is connected.

Make the same requirements at $C$. The ten six-sets at the
edge are still assumed nonblank. The connectivity condition
is automatic through four inactive partners, since disconnecting
a complete graph on five vertices takes at least four deletions.

In the previous proof at $D$, all $jr,kr$ for $r\in C$ are
labeled, since a blank here would still have an active
opposite partner. Start at the rainbow witness $t_1$ of color
1. At any vertex $r$ of color 1 the edges to $j,k$ have
distinct labels. Therefore every unrecorded edge $rs$ from
it is labeled, since a blank facing an active partner would
require a singleton at $r$. The two triangles with $j$ and $k$
force color 1 at $s$. Connectivity gives the same conclusion
throughout $C$, and this suffices for the proof.

For example, under six-set coverage it suffices that **at every
inactive miss, no two of its disjoint inactive partners differ
by a single exchange**. Indeed their omitted pairs form a
matching on seven points, giving both requirements. Active
partners remain unrestricted.
