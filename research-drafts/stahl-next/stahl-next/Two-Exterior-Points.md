# Mixed components on seven points

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

Under the hypotheses of the [two-point theorem](Two-Point-Components.md#theorem)
on a partial proper three-coloring of five-sets on twelve
points, allow this additional alternative independently
at any mixed component of effective exchanges.

* The union of its members has at most seven points, and
  their common intersection has at most one point.

**There are still at least 90 misses.** In particular the
union restriction works with no common point at all.
There is no further computation. The proof also shows
that in any mixed component on seven points, all
changes at common exterior points involve the same two
colors.

Assume at most 89 misses. By the previous theorem and
[combination argument](Singleton-Factor.md#combining-components)
we need only consider a new mixed component $J$ whose
members have $r\le1$ common points. We will prove an
average saving of 1496 per member, or reduce to cases
already covered.

## A graph on the two omitted points

Let $R$ be the common intersection and $H$ the complement
of the union. Every point of $H$ has a fixed exterior
color on $J$. Indeed a change at a common exterior point
puts that point into a member by the
[loss argument](Effective-Links.md#proof). Thus $|H|=5$:
with six or more such points, no common exterior color
could change at any exchange.

Write $Z$ for the remaining $z=7-r$ points. Draw an edge
$pq$ on $Z$ for each member
$$
                   C_{pq}=R\cup(Z\setminus\{p,q\}).
$$
The graph has no isolated vertices by the choice of $R$,
and is connected since the component is connected by
exchanges. Give $p$ the color of $q$ in the exterior of
$C_{pq}$. This vertex color is independent of the edge
chosen, by symmetry at an exchange. Thus at $C_{pq}$
the two assignments on $p,q$ are the vertex colors in
**reverse order**.

If $H$ has only one color, every edge joins vertices
of the other two colors and each vertex has a fixed
exterior assignment whenever present. This excludes
mixing. Otherwise **any two incident edges give an
effective exchange**. When the two nonexchange colors
are represented on $H$, they have common representatives
there. If one is absent from $H$, it must occur at the
shared vertex of the two edges at both members.

At a vertex of color $i$ all neighbors of colors other
than $i$ have the same color: two such colors cannot
change directly into each other. Moreover if $p,q$ have
color $i$ and $p$ is joined to both $q$ and a vertex $u$
of another color, then $qu$ is an edge. Indeed passing
from $pu$ to $pq$ changes the assignment at $p$ to $i$,
so the loss argument gives the edge $qu$. Thus across
each connected subgraph in one vertex color the neighbors
in other colors are the same. Contract the connected
components in each color. Each contracted vertex still
sees at most one other color, so connectivity gives at
most two vertex colors throughout the graph.

Both colors must occur by mixing. Write $X,Y$ for the
two parts of colors 1 and 2, with sizes $x,y$. Every
vertex has a neighbor of the other color by the
propagation just proved. Write $H_i$ for the classes on
$H$, of sizes $a,b,s$ for colors 1, 2, 3 respectively.
In particular $s\ge1$. For $u\in H_3$ the four-set
$H-u$ is an opposite set at every edge between parts.
Its extensions by all points of $X$ have color 2 and
by all points of $Y$ have color 1. All choices of
representatives there give members of $J$, so **all
$xy$ edges between the parts are present**. At least
one edge inside a part occurs or there is no mixing.

## Mandatory sites

Let $f_X,f_Y$ count the edges inside the parts,
$m=xy+f_X+f_Y$ and $L$ the number of triples of $Z$
containing an edge. There are
$$
                 d=s(abm+bx+ay+1)
$$
opposite four-sets. Indeed using no representatives in
$Z$ gives the edge together with the complement in $H$
of an external transversal. Using one gives a point of
$X$ and $H$ less representatives of colors 2, 3, or a
point of $Y$ and $H$ less representatives of colors 1, 3.
Using two gives $H$ less a representative of color 3.

Consequently the following is a lower bound on the misses.
$$
     m+rd+absL
       +bs\left(\binom{x}2-f_X\right)
       +as\left(\binom{y}2-f_Y\right).                       \tag{1}
$$
Here $absL$ denotes $a\cdot b\cdot s\cdot L$.
The members avoid $H$ and all the other sites counted
meet $H$. Each extension of an opposite set by a point
of $R$ is missed. With only external representatives,
adding another point of $Z$ to the opposite set must
also give a miss. Indeed an exchange would put a point
of $H$ in a member. This gives the triples containing
an edge. Finally, in the case of one representative in
$Z$, extending by the other end of a nonedge gives a
miss. An exchange would either put a point of $H$ in a
member or realize the nonedge. These last contributions
use no point of $R$ and are distinct by their counts
on $H$ and their sets of points in $Z$.

## Three colors on the fixed exterior

Suppose $a,b,s$ all positive. Then $abs\ge3$.
By interchanging the parts take
$x\le y$.

When $x\ge2$, $L\ge16$ at $z=6$ and $L\ge25$ at
$z=7$, counting the triples meeting both parts. The
members together with the nonedge terms of (1) give
at least $\binom z2$. For $z=7$ this yields at least
$21+75$ misses. For $z=6$ we also have $m\ge9$ and
$d\ge3m+7$, giving at least $15+48+34$.

Now let $x=1$, $n=y=z-1$, $f=f_Y\ge1$. Then
$$
                 L\ge \binom n2+\max\{n-2,(n-2)f/3\},
$$
by using one internal edge or counting incidences of
all internal edges with triples in $Y$. For $as=2$
we have $b=2$, so at $z=7$ the bound is at least
$21+4\cdot19$ and at $z=6$ at least $15+4\cdot13+4\cdot6$.
For $as=3$ we have $b=1$. At $z=7$ formula (1) gives
at least $96+2f$. At $z=6$ it gives at least $97+4f$
using $d\ge3(5+f)+17$.

The only other possibility with $as\ge2$ is $a=s=2$,
$b=1$, covered by the same $abs=4$ bounds. When $a=s=1$,
$b=3$ the $n$ edges between the parts give a preserving
product of type $421$ with a fixed four-class, a fixed
singleton and a pair varying on a star with $n$ edges.
The [pair discount](Shared-Columns.md#a-four-class-and-a-pair)
saves at least $4680-2674=2006$ per member when $n\ge5$.
Every internal edge has type $511$, saving 3086.

## Two colors on the fixed exterior

Suppose $b=0$ after interchanging the parts if needed.
Then $a+s=5$. There are no edges inside $X$, since
the assignments there would omit color 2. Write
$f=f_Y\ge1$. Call an edge between the parts a cross
edge and an edge in $Y$ an internal edge. If $s=4$
the [four-class theorem](Four-Pivots.md#theorem) applies.

### A cancellation at every mixed exchange

Let $p w$ be an internal edge and $u\in X$. For
$i\in H_1,j\in H_3$, the rows at $p w$ and $p u$
have a common opposite set $(H-i-j)+p$. On omission
of $ij$, with $w,u$ paired, each row disagrees at the
point exchanged. Both choices are direct, since even
at type $421$ one of colors 1, 3 has the four-class.
Thus the [square cancellation](Two-Point-Components.md#pricing-an-exchange-one-representative-at-a-time)
saves 120 at each row. Varying $i,j$ gives $120as$.
Each count specifies the omission, disagreement and
partner uniquely.

### The case $s=1$

Every cross row has type $511$ and every internal row
type $421$. Apply the
[pair discount](Shared-Columns.md#a-four-class-and-a-pair)
within each connected component of the internal graph.
If $d_p$ denotes the internal degree, the total discount
is $\sum_{p:d_p>0} d_p g(d_p-1)$ with the function $g$
of that table. This uses none of the mixed cancellations
above: at the omission $ij$ only the true pair swaps
within the internal graph were discounted, and cross
rows use just the direct $511$ estimate.

Each internal edge gives $2x$ mixed exchanges, each
saving $2\cdot120\cdot4$ over its two rows. After
reserving 1496 per member the total saving left is at
least
$$
      1590xy+\sum_{p:d_p>0}d_p g(d_p-1)-(4170-1920x)f .
$$
Since $x\ge1$ and $2f=\sum_p d_p$, this is at least
$1590xy-1125y\ge0$: the summand $d_p(g(d_p-1)-1125)$
is negative only at degree one, where it is $-1125$.

### Complementary triples when $a,s\ge2$ and $x\le2$

Here $as=6$ and $s=2$ or $3$. Formula (1) becomes
$$
               xy+6\binom y2-5f+r(6y+s).                      \tag{2}
$$
Consider a triple $U\subset Z$ such that both $U$ and
$Z-U$ contain an edge. Write $N$ for the number of these
triples. For each one consider the sites
$$
    A_h=R\cup(Z-U)+h\quad(h\in H),\qquad
    Q_{ij}=U+i+j\quad(i\in H_1,\ j\in H_3).
$$
The $A_h$, if colored, have the colors of their points
$h$ by the exterior assignments at the member for an
edge inside $U$. Color 2 is impossible at $Q_{ij}$ by
the disjoint site $(H-i-j)\cup e$ of color 2, where
$e$ is an edge in $Z-U$. Indeed $e$ has an end in $Y$,
and the other end is a representative of color 2 at
the corresponding member.

At least two of the sites displayed for $U$ must be
missed. If fewer than two $A_h$ are missed, each color
1, 3 still occurs there. With no loss all six $Q_{ij}$
are forced missed. With one loss, at least three $Q_{ij}$
are disjoint from a surviving $A_h$ of each color and
so forced missed. With two losses among $A_h$, if both
colors survive, some $Q_{ij}$ again meets neither of a
chosen pair of survivors. Thus equality at two misses
requires losing all $A_h$ of the smaller class and
coloring every $Q_{ij}$ with that smaller class color.

The sites at different triples are distinct and use
profiles outside (2). This adds at least $2N$ misses.
At $z=6$ complementary triples cannot both attain two,
since one could take disjoint $Q_{ij}$ of that same
color. Thus in this case we can also add $3N-10$.

Here are the counts.

* At $z=7,x=1$, the triples containing the point of $X$
  qualify when the complementary four points in $Y$
  contain an edge. There are at least $f$ such four-sets,
  since each edge occurs in six and each four-set has at
  most six edges. Triples in $Y$ contribute at least
  $4f/3$ by the same incidence count. Thus (2) plus $2N$
  gives at least $96-f/3\ge91$.
* At $z=7,x=2$, exactly one point of $X$ gives 20
  qualifying triples. No such point gives at least $f$
  triples by incidences in $Y$, and two such points
  give at least $f/2$ by incidences in complementary
  four-sets. The result is at least $110-2f\ge90$.
* At $z=6,x=1$, triples in $Y$ give at least $f$ by
  incidences and their complements give as many again.
  For $f\le2$, (2) plus $2N$ is at least $95+s-f$.
  For $f\ge3$, (2) plus $3N-10$ is at least
  $85+s+f\ge90$.
* At $z=6,x=2$, using one point of $X$ gives 12
  triples. Using none gives at least $2f/3$ and the
  complements of these contribute again. Thus (2) plus
  $3N-10$ is at least $94+s-f\ge90$.

### Sharing with the cross rows when $a,s\ge2$ and $x\ge3$

Fix $p\in Y$. The cross rows $p u$, $u\in X$, have a
true singleton factor of $x$ choices in color 2, with
both other classes fixed. Use only swaps within that
slice. For $s=2$ the cross rows have type $421$ and
the [true singleton savings](Positive-Packing.md#which-components-need-a-separate-charge)
give a saving of at least $3120(x-1)-2674\ge3566$
per row. For $s=3$ they have type $331$ and the
[two-triple bound](Shared-Columns.md#two-triples-and-a-singleton)
gives a saving of at least 1766 per row.

Each internal row $C=C_{p w}$ has type $322$. Use direct
choices with the initial charge 12514. Count only its
own saving in the mixed cancellations above, obtaining
$720x$ for each of its two ends. We now charge some
of its other disagreements to columns already paid at
the cross rows.

At the end $p$ set $D=C+w$. For the omission $wi$,
$i\in H_1$, the disagreement at $j\in H_3$ can use
the column $D^c-j$. There are six such choices. If a
point $u\in X$ is paired to a point $i'\in H_1-i$,
then the cross row $D-u$ omits $u i'$ and has a direct
disagreement at $j$. Its
[common column](Shared-Columns.md#a-saving-at-a-common-split)
is exactly $D^c-j$.

* For $s=2$, if a point of $X$ is paired to $j$,
  the reverse at that cross row already marks $D^c-j$.
  Otherwise the cross disagreement just described
  is paid in full: in the singleton-only count at an
  omission $u i'$ it could have been discounted only
  by pairing $j$ to another point of $X$. We can
  therefore use this column whenever $X$ is paired
  to any point of $(H_1-i)+j$. This set has three
  of the five available positions, so the event is
  certain for $x\ge3$. The saving is 3600 at this end.
* For $s=3$, the cross group already pays $D^c-j$
  whenever a point of $X$ is paired to $H_1-i$. Indeed
  all members of this sharing group have the same
  disagreement at $j$, with no discount for a true
  swap to $j$ and no reversal. The probability is
  $x/5$. Use also the six choices with 1 and 3
  interchanged. The corresponding probability is
  $1-\binom{5-x}2/10$ since $H_3-j$ has two points.
  This gives at least $3600(3/5+9/10)=5400$ at this end.

The savings specify distinct internal charges: the
omitted variable point determines the end, and the
mixed cancellations instead omit two fixed points.
A paid cross column can cover several disagreements
at once.

For $s=3$ the discount at an internal member is at
least $2(2160+5400)=15120$, exceeding $12514+1496$.
For $s=2$ it is at least $2(2160+3600)=11520$,
leaving at most 2490 per internal edge to reach the
same target. The cross rows have a surplus of at least
$3566-1496=2070$ per member. Since $x\ge3$, $y\le4$
and $f\le\binom y2$, we have $2070xy\ge2490f$.

This proves the required saving in every remaining case,
so the previous packing and crossing arguments give the
claimed ninety misses.
