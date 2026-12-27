# No single empty core

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a cover on sixteen points by $7+W$ intersecting five-families
with demand $1+e(S)$ and arbitrary nonnegative integral weights of
sum $W$, **every deficient four-set has at least two empty cores**
among the nonempty restrictions to its complement. No maximality
is needed.

Indeed at least one is required by the
[extension count](Lower-Deficient.md#a-covering-condition-on-the-cores).
If there is just one, the [single empty core theorem](Lower-Single-Empty.md#theorem)
and [the two partitions of eight points](Lower-Three-Five.md#theorem)
show that there are exactly two cores of size at least two and that
$P=\{y\in Y:a_y=1\}$ has size at least nine. Since the two cores
cover $P$ it has size at most ten. At ten the cores are disjoint
five-sets. Split $P$ into two five-sets taking two from one core
and three from the other. Both would require the same empty-core
color, impossible.

We treat the remaining case of nine points. The finite calculation
is a lemma about the four-cube only.

## One point with two surplus colors

Write $U=P$ and partition it into $A,B$ of sizes four and five,
respectively, each contained in its own larger core. This is
possible by assigning each point to a core containing it, since
neither can take more than five points. Write $R$ for the family
giving the empty core. Every five-set in $U$ avoiding both whole
blocks requires $R$ and all its points' singleton families. As
before, a singleton family means the original family whose
restriction to $Y$ has the indicated singleton core.

We have $a(Y)=8$, so among the three remaining points in $Y$
one point $v$ has $a_v=-1$ and the other two have entry zero.
There are $2+e_v$ singleton families at $v$, and $1+e_w$ at each
of the other two points $w$. For any mixed four-set $Q$ of $U$
meeting both blocks, $U\setminus Q$ is compulsory for $R$.
Consequently $Q+w$ cannot use $R$ or any larger core color and
requires every singleton family at its points. At $Q+v$ at most
one singleton family at its points can be absent.

Pair $A$ internally and likewise pair four points of $B$, omitting
one point $b$. The full choices $p$ of one point in each pair
form a four-cube. Write $p^*$ for the opposite choice.
Consider sites $S\subseteq p\cup X$ of size five, for any $p$.
Neither $R$ nor any singleton family centered at either $w$ can
serve them, using $U\setminus p$ and $p^*+w$ respectively. A
singleton family at $u\in U$ cannot serve unless $u\in S$. Indeed
if $u\notin S$ we can choose $p$ extending $S\cap U$ and avoiding
$u$, so $U\setminus p$ requires the family.

Let $\mathcal K$ be the $2+e(X)$ families giving the two larger
cores or absent from $Y$. The only other possible contribution
to demand $1+e(S\cap X)$ comes from singleton families centered
at $v$. Label a vertex $p$ with any such family serving any
$S\subseteq p\cup X$, leaving $p$ free if none does.
**The label is unique and adjacent labeled vertices have the same
label.** For two occurrences at the same vertex use $Q=p^*$.
For adjacent vertices $p,q$ use $Q=U\setminus(p\cup q)$, which
contains $b$ and three points meeting both blocks. In both cases
$Q+v$ misses the two sites, so at most one family can occur.
In particular $\mathcal K$ can be short by at most one at any
of our sites.

## Exact palettes on edges

Write $F$ for the free vertices. Call an edge free if it has at
least one end in $F$. Its common triple $D$ is contained in that
free choice, so for any pair $L\subset X$ the site $D\cup L$
requires at least $1+e(L)$ colors of $\mathcal K$.

Call $p$ good if there is a free edge incident with $p$ and
also one incident with $p^*$. For a good $p$ let $D,D'$ be the
common triples of any such two edges, respectively. For each
$L\subset X$ of size two, the disjoint sites
$$
                D\cup L,\qquad D'\cup(X\setminus L)
$$
require together exactly $2+e(X)$ colors of $\mathcal K$.
Hence their palettes are complementary and neither can have
any excess. Holding one fixed and varying the other, we see that
the first palette depends only on $p,L$. Write it $C_p(L)$.
We have
$$
           C_{p^*}(X\setminus L)=\mathcal K\setminus C_p(L).
$$
Join adjacent good vertices when their edge or its opposite is
free. Then $C_p(L)$ is constant along each component, immediately
for a free edge and by complementation for its opposite.

This graph **cannot connect a vertex to its opposite**. Otherwise
the component contains a free vertex $q$, since it is closed under
opposition and has an edge. Throughout it, $C_q(L)$ and
$C_q(X\setminus L)$ are complementary. For each $x\in X$, all
the $\mathcal K$ colors serving $q+x$ lie in $C_q(L)$ for every
pair $L$ containing $x$, by disjointness from
$D'\cup(X\setminus L)$ on a free edge at $q^*$. Thus the four
palettes at $q+x$ are pairwise disjoint, using a pair separating
any two points. They need at least $4+e(X)$ colors since $q$ is
free, impossible.

## The four-cube check

For any subset $F$ of the four-cube, one of the following holds.

1. Any two opposite vertices both outside $F$ are in the same
   component of the graph induced outside $F$.
2. The graph on good vertices defined above has a path between
   opposite vertices.
3. The graph outside $F$ consists of two components, one a
   singleton.

For a direct check, run [the enumeration](lower16_surplus.py).

~~~bash
leancap-run python3 -B lower16_surplus.py
~~~

Number vertices $0$ through $15$ by their four bits, toggle one
bit for adjacency and take $p^*=15-p$. For each of the $65536$
vertex masks, compute components by extending a queue along the
indicated edges until exhausted. The vertices on free edges are
$F$ and their neighbors. Intersect this set with its opposite to
obtain the good vertices, joining adjacent ones exactly if one end
belongs to $F$ or its opposite. The first test succeeds $44286$
times and the second another $21170$ times. In the remaining
$80$ cases the component sizes outside $F$ are $1,10$ in $64$
cases and $1,11$ in $16$ cases.

## Paying for the labels

Pair $X$ internally to complete a matching on twelve points.
Every retained five-set has three or four points of $U$ extending
to a full choice. Use one extra color on sites requiring a label.
In case 1 this is intersecting, since disjoint sites extend to
opposite choices, which would have the same label by connectedness.
Two disjoint sites cannot use the same original singleton family.

Case 2 was excluded above. In case 3 use the extra color only for
the larger component, where there is just one label. A site bearing
a label at the isolated vertex must use all four points of that
choice, since otherwise its label would also occur at a neighbor.
This costs at most four losses, one per point of $X$.

Thus $3+e(X)$ colors meet demand $1+e(S\cap X)$ with at most four
losses on the matching. This contradicts
[ten losses](ten-losses.md#theorem) and proves the theorem.
