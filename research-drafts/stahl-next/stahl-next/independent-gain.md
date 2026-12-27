# How many independent four-sets can one class pay?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimal improvement below 27](two-loss.md#theorem) with no
marks, break any remaining ties by maximizing the number of
Hilton–Milner classes. After deleting their centers and colors,
**twelve or thirteen points remain**. The [marked upper bound](crossing-degree.md#theorem)
and the [common lower bound](return-eleven.md#theorem) therefore
leave just these two orders for either weight. The statement
also holds in the constrained problem, since at mass zero the
smaller-trace requirements are empty.

We prove the new upper bound. Write $U$ for the retained $m$
points, $12\le m\le15$ by the [earlier count](pair-layers.md#result).
All $m-7$ remaining classes were regular on the original ground,
meaning diversity at least two. Two simple facts concern the
**original** classes.

* If a class has just two members off some point $x$, both are
  private. Otherwise keep the other as the single exception at
  $x$ and take the full Hilton–Milner family. This keeps every
  old payment through $x$ and increases the number of these classes.
* Form $G$ from all pairs in $U$ meeting every member of some
  original class. These pairs [never repeat](crossing-degree.md#which-edges-may-repeat).
  The leaves of a pair star of one class are independent in $G$.
  An edge between them would supply every member of that class
  missing the center. Replacing by a star and deleting the center
  contradicts minimality. Three-leaf stars have distinct centers
  by the [two-saving bound](two-savings.md#what-this-gives-for-a-single-saving).

Every extension of an edge is forced in its class. This alone pays
the nonindependent four-sets. How much of the rest can each class
supply?

## Allowances and charges

Let $d_1\le\cdots\le d_m$ be the degrees in $G$, $s_k=\sum_{i\le k}d_i$
and $g=m-8$. A class has either $t=0,1,2,3$ pairs in a star or a
triangle, denoted by $t=5$. Subtracting all forced members from
the [retained bounds](retained-pairs.md#theorem) gives allowances
$R_t$. For **independent** members in $U$ one can subtract the
additional charges $c_t$ in this table.

| $t$ | $R_t$ | $c_t$ |
|---|---|---|
| 0 | $13m-69$ | $\min(g,\lceil3s_8/2\rceil)$ |
| 1 | $9m-52$ | $\min(2g,\lceil3s_6/2\rceil)$ |
| 2 | $4(m-3)-10$ | $\min(g,s_4)$ |
| 3 | $m-4$ | $\max(0,\min(g,d_2,d_3-1))$ |
| 5 | 0 | 0 |

For the first three rows take a maximal regular completion on
$U$ by [restriction with diversity two](nonstar-ten.md#restriction-while-preserving-diversity).
If it acquires a new pair, the [missing extensions](retained-pairs.md#charging-each-new-pair)
already cost at least $g,2g,g$ respectively. Otherwise it has
exactly the indicated pairs. We can assume the actual independent
count exceeds $R_t$ less this respective gap. In particular the
completion is missing fewer than that many members from the
actual restriction. Every member of the completion outside the
forced list containing a graph edge counts against the gap,
whether present in the restriction or absent.

### No retained pair

The completion has covering number at least three and size
greater than $12m-61$. By [Huajun Zhang, Theorem 1.3 and the
rank-four formula](https://arxiv.org/pdf/2611.00149#page=3) it is
$G_1(m,4)$. The theorem requires maximality, $k\ge4$ and $m>2k$.
In the [construction in Section 1.1](https://arxiv.org/pdf/2611.00149#page=2)
take a point $x$, disjoint sets $A,B$ of sizes three and four
away from $x$, and $p,q\in B$ distinct. The three exceptions are
$A+p,A+q,B$. Through $x$ take all extensions of the 13 triples
formed with an edge of $K_{A,B}$ or the pair $pq$.

No graph edge lies in any of those triples since that would cost
$m-3$ extensions. Also $x$ has no neighbor outside these eight
points, since one would cost 13 members. Each edge inside $A$ or
inside $B$ costs at least three distinct members using $x$, the
edge and one point of the opposite part. For each edge between
$A\cup B$ and the exterior, again use $x$, the edge and a point
of the opposite part. These members have a unique exterior point
and are counted at most twice. Thus at least $3/2$ times the sum
of the eight degrees is lost. This proves the first charge without
requiring the original class itself to have covering number three.

### One retained pair

For the pair $xy$ the two links away from it are cross-intersecting
triples on $r=m-2$ points, each with empty intersection. Otherwise
there would be another pair. If both links have at least three
members then
$$
 |P|+|Q|\le7r-22=R_1-2g\qquad(10\le r\le13).
$$
This finite cross-intersection bound works for arbitrary such
links. Enlarge to mutual closure, order the smaller first and
use [closed triple generation](eleven.md#all-large-nonstars)
with opposite size at least $\lceil(7r-22)/2\rceil$. If the
opposite link has a common point, shrinking it further cannot
lead to a nonempty link with empty intersection. The test
`triple_gap` also requires empty intersection on the smaller side
at output.

| $r$ | Closed states including the start | Largest sum |
|---|---|---|
| 10 | 505 | 48 |
| 11 | 418 | 55 |
| 12 | 416 | 62 |
| 13 | 290 | 69 |

Consequently one link consists of two disjoint triples $A,B$.
Say the exceptions off $x$ in the completion are $y+A,y+B$.
The extras through $x$ contain an edge of $K_{A,B}$ and avoid $y$.

The original exceptions off $x$ are also these two. Indeed every
such exception contains $y$. One outside $U$ has at most two
further points in $U$, so misses at least three edges of $K_{A,B}$.
Extend each of those edges with $x$ and any fourth point in $U$
avoiding the exception. At least $3(m-6)-3\ge2g$ members are
missing, since two such lists have at most one common member.
Thus all exceptions are inside $U$, and regularity requires both.

By privacy there are no edges inside $y+A$ or $y+B$. An edge
from $x$ to $A\cup B$ loses at least $3(m-4)-3$ extras, using
the three edges to the opposite part. Two edges between $A$ and
$B$ lose at least $2(m-4)-1$. Each count exceeds or equals $2g$.
A single edge between the parts costs at least four extras by
using a fourth point within the two parts. Edges to the exterior
of $\{x,y\}\cup A\cup B$ cost three extras each with repetition at
most two as before. This pays at least $3/2$ per incidence in
$A\cup B$.

### Two retained pairs

Let the pairs be $xa,xb$. In the completion the extras off $x$
are $ab+e$ for edges $e$ of a graph $B$ on $N=m-3$ points with
no common vertex. Extras through $x$ are given by triples covering
$B$. At least one such triple exists, else $ab$ is another pair.

Unless $B$ consists of just two disjoint edges, the sum of the
number of edges and covering triples is at most
$3N-5=R_2-g$. Indeed if $B$ is a matching of size three the sum
is eleven, and a larger matching has no covering triple. Otherwise
choose a vertex $v$ of maximum degree $d\ge2$. Write $C$ for the
nonempty edges avoiding $v$ and $D$ for their two-point covers on
the remaining $N-1$ vertices. Then $|C|+|D|\le2N-4$.

* If $D$ is empty then $d\le3$, since a covering triple through
  $v$ is impossible. A covering triple bounds the edge count by nine.
* Otherwise two nonempty cross-intersecting pair families on
  $M=N-1\ge8$ vertices have sum at most $2M-2$. A singleton
  allows $2M-3$ opposite edges. If both have at least two edges,
  each has at most $M$ by meeting two. A disjoint pair on one
  side leaves at most four edges on the other. If neither has a
  disjoint pair, each is a star or a triangle.

The triples through $v$ number $|D|$. Those avoiding $v$ contain
all its neighbors, so their count plus $d$ is at most $N-1$.
This proves the gap.

For the two disjoint edges write $A,B$ for their two endpoint
sets. All four triples through $x$ and an edge of $K_{A,B}$
are transversals of the original family. An original witness
avoiding one would have at most three points in $U$ and forbid
at least $m-6$ extensions. Thus all exceptions off $x$ contain
$a,b$ and a two-cover of $K_{A,B}$. Both $ab+A$ and $ab+B$
are needed and private. An edge from $x$ to $A\cup B$ or between
$A$ and $B$ loses at least $m-5$ extras. All remaining incidences
in $A\cup B$ go to the exterior. They cost two extras each with
repetition at most two. This gives $c_2$.

### Three retained pairs

Write $L$ for the three leaves at $x$. All original exceptions
off $x$ are $L+p$ for distinct fourth points $p$. With at least
four exceptions there are no extras through $x$. Independent
extras are then bounded by $|U-(L\cup N_G(L))|$, losing at least
$d_3-1$ by the largest degree on $L$. With three exceptions
there are at most four extras in total.

With two exceptions $L+p,L+q$, both are private. If either fourth
point is outside $U$ there is at most one retained extra. Otherwise
$p,q$ lie outside $L\cup N_G(L)$. The only further extras are
extensions of $xpq$ avoiding $L$. If $xpq$ contains an edge, none
are independent. If independent, each neighbor of $p$ or $q$
costs an extension, losing at least $d_2$. For a placed graph
we use the stronger bound
$$
 \max\left(4,\ |U-(L\cup N_G(L))|,\
 \max_{p,q}\left[2+|U-(S\cup N_G(S))|\right]\right)
$$
where $S=\{x,p,q\}$ must be independent and $p,q$ range as above.
Here $L\subset N_G(S)$.

## From allowances to graphs

Let $I$ count independent four-sets. The [center graph](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers)
bounds the loss by $D'=\min(29,43-m)$. A necessary condition is
$$
 I\le D'+\sum_i(R_{t_i}-c_{t_i}).
$$
We also require the sum of all size caps to be at least
$\binom m4-D'$. For a lower bound retain the open wedges in the
[degree estimate](crossing-degree.md#a-degree-bound-for-independent-four-sets).
Writing $e$ for the edge count and $O$ for the number of unordered
nonadjacent pairs of neighbors summed over their centers, we have
$$
 48I\ge\sum_v L_p(d_v)-pme+pO,\qquad
 O\ge\sum_{i:t_i\ne5}\binom{t_i}2.
$$
In fact the exact sum of common-neighbor counts over edges is
$\sum_v\binom{d_v}2-O$. The wedges specified by distinct stars
are distinct. For prices $0,4,\ldots,96$ the tables $L_p$ are
convex, checked by second differences. Enumerate the eight smallest
degrees in order, bounding the remaining sum of table entries by
balancing degrees with total fixed by $2e$. The same bound on
partial lists allows early stopping. Retain the largest allowed
$I$ among passing degree lists for each profile.

At fifteen only five and six three-edge stars remain, with the
other classes having no pairs. Even before the charges the limits
are 461 and 346, below the [independent-leaf bounds](pair-layers.md#the-unmarked-stars-at-sixteen)
495 and 369.

At fourteen there are 66 profiles. Place triangles first, then
stars in order of decreasing size. As in [the layer test](pair-layers.md#how-far-can-the-pairs-cover)
sort points in each current cell by their new roles, then split
the cell. For a single edge allow just one order of its endpoints.
Keep only distinct edges, independent leaves and distinct centers
of three-edge stars. When a group is placed subtract its overlap
with the union already paid from the room for excess. Initially
the room is the retained upper bound for $I$ plus the sum of all
forced counts minus $\binom m4$. At a full placement recompute
the charges using actual degrees and the stronger three-leaf test.
Apply these to the **raw** limit $D'+\sum_i R_{t_i}$, so no charge
is taken twice.

### The 32 final tests

There are 3,436,090 placement prefixes. The remaining cases all
have two classes without pairs. Omit the two zeros in the notation.

| Types | 55333 | 55532 | 55533 | 55551 | 55552 | 55553 | 55555 |
|---|---|---|---|---|---|---|---|
| Placements | 3 | 1 | 7 | 1 | 4 | 6 | 10 |

Except for 55551, pack triples of pairwise disjoint four-sets among
the independent sites, using no site twice. The two arbitrary
classes miss at least one per triple. The greedy packing in each
case exceeds 29 plus the **full** extra allowances of the other
five classes. Its fixed ordering is immaterial to validity.

### Four disjoint triangles and the remaining pair

In the sole 55551 placement these five groups have disjoint
supports. The 81 choices of one point from each triangle form
$[3]^4$. None is paid by any of the five classes. The two other
classes must cover at least 52 words, so one has at least 26.

In fact any intersecting family of $f\ge25$ words in $[3]^4$
fixes a coordinate. To see this use adjacency by disagreement
everywhere. The adjacency matrix is the fourth tensor power of
$J_3-I_3$, with eigenvalues $16,-8,4,-2,1$ according to the
number of nonconstant factors. For coordinate counts $a_{ij}$
the squared norm of the indicator projected to one nonconstant
factor is
$$
 w=\sum_{i=1}^4\left(\sum_{j=1}^3 a_{ij}^2/27-f^2/81\right).
$$
Independence gives $0\ge16f^2/81-8w-2(f-f^2/81-w)$, hence
$\max a_{ij}\ge (7f-27)/12>12$.

At such a coordinate let the largest slice have size $a\ge13$.
Another slice of size $b$ is cross-intersecting with it on
$[3]^3$. The disjointness matrix there has row sum eight and
norm four on the complement of constants. Subtracting means and
applying Cauchy–Schwarz gives $4ab\le(27-a)(27-b)$. If another
slice is nonempty, $a\le19$ since one word forbids eight. Then
$$
 f\le a+\frac{54(27-a)}{27+3a}<25
$$
by convexity and checking 13 and 19. This proves the assertion.

Thus at most two of the 27 words through a fixed point $v$ are
missing. Every original member avoiding $v$ that takes at most
one point per triangle misses at least eight of these words,
impossible. All members avoiding $v$ are therefore supplied by
the triangle classes, even if they use deleted points. Replace
by a star and delete $v$, contradicting minimality.

## Replay

Run `leancap-run bash replay-independent.sh` in this folder.
[independent_gain.py](independent_gain.py) checks the triple
bounds and degree lists. [unmarked_graph.hpp](unmarked_graph.hpp)
places the graphs, with the final packing and support checks in
[independent_gain.cpp](independent_gain.cpp).
