# How many losses can avoid a pair?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Statement

In a partial proper three-coloring of the five-sets on twelve
points take two points $p,q$ and let $V$ be the other ten.
Call a four-set $S$ in $V$ damaged if $S+p$ or $S+q$ is missed.
Let $b$ count damaged four-sets. There is **no restriction on
disjoint misses** or on the sites containing both points.

**If $b\le5$, at least 90 sites are missed.** More precisely,

| $b$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| All misses, at least | 100 | 98 | 96 | 93 | 91 | 90 |

The first bound is sharp. Partition $V$ into five-sets $L,R$.
Use green on every site through $p$. Among the others use red
for at least three points of $L$. Use blue for at least four
points of $R$, or for $q$ together with at least two points
of $R$. Two blue sites meet since they either share $q$ or
take at least six points of $R$ between them. The 100 misses are
the ordinary sites with two points of $L$ and three of $R$.

## A boundary estimate on ten points

Write $\bar X=V\setminus X$ and $\overline{\mathcal A}$
for the complements of the members of a family. Let $N$ be
closed neighborhood in the Johnson graph on five-sets of $V$.
For a 2-intersecting family $\mathcal I$, put
$$
  K(\mathcal I)=\tfrac12|N(\mathcal I)\cap\overline{N(\mathcal I)}|,
  \qquad
  F(t)=\max_{\mathcal I}
       \big(|\mathcal I|-(K(\mathcal I)-t)_+\big).
$$
Here is the boundary estimate needed below.

| $t$ | 0 | 3 | 6 | 9 | 12 | 15 | 19 | 24 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $F(t)$ | 26 | 26 | 26 | 27 | 27 | 28 | 30 | 31 |

For example taking at least four points from $L$ gives size 26
and $K=0$. Each function in the maximum is increasing in the
weak sense and 1-Lipschitz, so the same holds for $F$.

Shift toward an earlier point $x$ from a later $y$. This
preserves 2-intersection. Indeed a new violation needs a
moved set and a retained set using $y$ alone. The latter's
mate using $x$ was present, and together with the original
version of the first set already gives a violation.

Closed neighborhood after a shift lies inside the shift of
the old closed neighborhood. Write a moving pair as
$A+x,A+y$. Distances to a fixed vertex containing both or
neither of $x,y$ agree. Between two moving pairs the distance
between like sides is the distance of their four-set bases,
and between unlike sides it is one more. Thus a neighbor on
at least one side before the shift is necessary for any
neighbor afterwards. A neighbor on the $y$ side afterwards
requires neighbors on both sides before, either from a witness
using both or neither point, from a pair retained in full,
or because a witness at the larger distance works on both sides.
This proves the inclusion. Shifting the neighborhood cannot
increase its number of complementary pairs. Two moving pairs
whose four-set bases are complementary off $x,y$ have the
same sizes as before, and placing their singletons at $x$
minimizes matches across opposite sides. Repeat until shifted.

A shifted family is an ideal in the coordinate order on the
sorted five-sets. In [the checker](protected_pair.py) the
lower and upper ideals of vertex $i$ are `lo[i]` and `hi[i]`.
Exclude any vertex meeting some member of its lower ideal in
at most one point. At each step either take the chosen vertex
with its still available lower ideal, excluding the upper ideals
of all new incompatible vertices, or exclude its whole upper
ideal. Drop the inclusion case if any incompatibility lies
inside the selected family. Keep the union of closed neighborhoods
of selected vertices and its complementary image. Their
intersection can only grow, so adding one per undecided vertex
to each current objective gives an upper bound. Each selected
family itself witnesses its current scores. This proves the
table by the finite search.

## An integer on the Johnson graph

For each $X\in\binom V5$ enlarge the two palettes in
$X+p,\bar X+q$ to complementary subsets of the three
colors. The two original palettes are disjoint. Both are
nonempty unless all five four-faces of $X$ or of $\bar X$
are damaged. In this exceptional case put the pair $X,\bar X$
aside, which costs at most one complementary pair since $b\le5$.
Order the nonempty proper palettes around the
[hexagon](hexagon.md#complementary-palettes)
$$
                     1,12,2,23,3,31 .
$$
Index the positions from 0. Write $P(X)$ for the enlarged
palette at $X+p$. At an edge $X,Y$, with
$S=X\cap Y$ and $T=\overline{X\cup Y}$, keep the edge
if neither $S$ nor $T$ is damaged. The kept edges are closed
under complementation. On such an edge $P(X),P(Y)$ intersect
by $S+p$ and their union omits the color of $T+q$. Their
hexagon distance is therefore at most one.

The kept graph, omitting the exceptional pair if present, has
a vertex order in which each vertex after the first has a
nonempty connected set of earlier neighbors. Connectivity
here is in the subgraph on those neighbors. The
[checker](protected_pair.py) constructs these orders for all
choices of five damaged rows, allowing repetitions to pad
smaller nonempty cases. With no damage use the Johnson order
by distance from a base vertex. The neighbors one step nearer
the base form a connected grid and each same-level neighbor
has a common neighbor one step nearer the base. See also the
[triangle argument](winding.md#the-lift).

To see the completeness of the check record the ten membership
vectors in the rows. When appending one row of weight four,
choose how many points of each current type to use, then sort
the vectors and minimize over permutations of the row labels.
These operations use ground and row symmetries.
For each final pattern remove every edge inside the clique
of sets containing a damaged row and inside the complementary
clique. The exceptional pair, if present, is isolated.
The checker verifies there are no other isolated vertices.
Starting with one remaining vertex, greedily add vertices
satisfying the stated condition. Only success of the resulting
order is needed.

Consequently there is a function $f$ lifting the palette indices
to integers and changing by at most one on every kept edge.
Start with any lift at the first vertex. Each earlier neighbor
of a new vertex specifies a unique lift within one of its
own value. Two adjacent earlier neighbors specify the same lift,
since a walk of three unit steps returning modulo six returns
as an integer. Connectivity proves consistency.

Set $D(X)=f(X)-f(\bar X)$, assigning zero at the exceptional
pair. Put
$$
 \mathcal H=\{X:D(X)\ge2\},\qquad
 \mathcal Z=\{X:D(X)=0\}.
$$
Then $D(\bar X)=-D(X)$ and its change along each kept edge is
at most two. Outside the exceptional pair every colored $X$ uses
a color of $P(X)\setminus P(\bar X)$, since it also lies in $X+q$.
On a complementary pair with $|D|=1$ the palettes are nested,
so at least one site is missed. At $D=0$ both are missed.
Thus ordinary misses number at least
$$
                      126-|\mathcal H|+|\mathcal Z|/2-2e,        \tag{1}
$$
where $e=1$ for the exceptional pair and $e=0$ otherwise.

## Paying for a damaged row

For each damaged $S$, its six extensions in $V$ index six
different complementary pairs. On those extensions count
$h_+$ with $D\ge2$ and $h_-$ with $D\le-2$. Mark for deletion
from $\mathcal H$ the members corresponding to the less
frequent of these two signs, breaking ties either way.
Reserve all six complementary pairs except the ones from
the more frequent sign. This reserves the deleted pairs too.

Let $\mathcal I$ be the undeleted part of $\mathcal H$, $r$
the number of deleted members and $s$ the number of distinct
reserved pairs. Then $r\le3b$ and $r+s\le6b$, since
$\min(h_+,h_-)+6-\max(h_+,h_-)\le6$ on each row.

The family $\mathcal I$ is 2-intersecting. It contains no
opposite pair, and no edge joins it to $\overline{\mathcal I}$.
On kept edges this follows from the bound on changes in $D$,
and in every deleted clique or its complement at most one
sign survives.

Every vertex in $N(\mathcal I)\cap\overline{N(\mathcal I)}$
has neighbors in both $\mathcal I$ and $\overline{\mathcal I}$.
If its $D$ is positive, its edge to the negative neighbor
must be deleted. In the corresponding clique, the negative
neighbor survived, so the vertex belongs to a reserved pair.
The same argument applies with signs reversed. Thus
$K(\mathcal I)\le|\mathcal Z|/2+s$. In particular for any
upper bound $R\ge r$ with $R\le6b$,
$$
 |\mathcal H|-|\mathcal Z|/2
      \le r+F(6b-r)\le R+F(6b-R),                               \tag{2}
$$
by the Lipschitz property. For $b\le4$ use $R=3b$ in (2)
and add at least $b$ misses to (1) for the damaged rows.
These are the first five bounds in the statement.

## The detour with five damaged rows

Suppose $b=5$. A row is double if both of its extensions into
$p,q$ are missed. Write $d$ for the number of doubles.

Consider a nondouble damaged row $S$ with two extensions
$X=S+x,Y=S+y$ in $V$ having opposite large signs, meaning
$D(X)\ge2$ and $D(Y)\le-2$ or the reverse. Put
$T=\overline{S+x+y}$. If $T$ is undamaged, then every two-step
path between $X,Y$ through $Z=S-a+x+y$, for $a\in S$,
uses at least one deleted edge. Indeed a kept path would
bound both $|f(X)-f(Y)|$ and $|f(\bar X)-f(\bar Y)|$ by two.
One of these is at most one. If $S+p$ is colored, the palettes
at $X,Y$ have a common color there and omit the color of $T+q$.
If $S+q$ is colored, the analogous statement holds at
$\bar X,\bar Y$ using $T+p$. In either case distance at most
one modulo six together with the integer bound of two gives
the assertion. This would bound the change of $D$ by three,
a contradiction.

On the two-step path just considered the upper union has
complement $T$ on both edges. Therefore one of $S-a+x,S-a+y$
is damaged for each $a$. These are four distinct other rows.
None is disjoint from $S$. Consequently for any other pair
of opposite large signs on this clique, its own $T$ is again
undamaged and the same four rows must block the detours.
In particular every opposite-sign pair uses the point added
in any one fixed blocking row. Thus $\min(h_+,h_-)\le1$.

It follows that if $\min(h_+,h_-)\ge2$ on a nondouble row,
every opposite-sign pair gives a damaged $T$ disjoint from
$S$. The $h_+h_-$ choices give different rows. Hence
$h_+=h_-=2$ and all four other rows are disjoint from $S$.
They lie on six points, so each meets the other three.
Thus at most one nondouble row has minimum at least two.
We obtain $r\le3d+(5-d)+1=6+2d$.

Combine (1), (2), and the $5+d$ single-point misses. The
following table bounds the total even after subtracting two
for the exceptional pair in every case. Use monotonicity
to bound $F(30-R)$ by the entries in the boundary table.

| $d$ | $R$ | Upper bound on $F(30-R)$ | $126-R-F(30-R)-2+5+d$, at least |
|---:|---:|---:|---:|
| 0 | 6 | 31 | 92 |
| 1 | 8 | 31 | 91 |
| 2 | 10 | 31 | 90 |
| 3 | 12 | 30 | 90 |
| 4 | 15 | 28 | 90 |
| 5 | 15 | 28 | 91 |

## Replay

Use Python 3.10 or later with assertions enabled.

~~~sh
leancap-run python3 -B protected_pair.py
~~~

The boundary columns are the initial pool, visited nodes and
eight maxima. The lift columns are the row count after padding,
the number of patterns, and the number with an isolated pair.

~~~text
boundary 120 1637 [26, 26, 26, 27, 27, 28, 30, 31]
lifts 5 3555 1
~~~
