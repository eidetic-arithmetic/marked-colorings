# Two edges seeing three names

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Cube lemma

Give the vertices and edges of a cube of dimension at least two
names from $\{0,1,2\}$. At $v$ let $P(v)$ consist of the name
$f(v)$ of the vertex and the names of its incident edges. Suppose
$f(-v)\notin P(v)$, where $-v$ is the opposite vertex.
Call an edge complete when its two endpoint palettes together
contain all three names.

**Some vertex and its opposite are each incident to a complete edge.**

Each palette has size at most two. Whenever both ends of an edge have
size two and the opposite vertex names differ, the edge is complete.
The missing name at either end is exactly the opposite vertex name.

Suppose the conclusion fails. Label each vertex by
$(f(v),f(-v))$, a position on the hexagon
$$
                    01,02,12,10,20,21.
$$
Opposite cube vertices get opposite positions. A step cannot go
halfway around the hexagon. In a swap $01\to10$, both the edge and
its opposite require name 2, making both complete. Thus every oriented
step has a unique signed length between $-2$ and $2$.

Some square has nonzero total length. Otherwise every closed walk
has length zero, by interchanging consecutive distinct coordinate
flips and canceling backtracks. But a path to the opposite point
has length three modulo six. Following it by its opposite doubles
this length, since rotating the labels halfway preserves signed
steps.

Orient that square with positive total, necessarily six. Two successive
length-two steps are impossible. By permuting names and if needed
taking the opposite square we can write these as $01,12,20$.
On these two edges the forced names are $0,1$ and on their
opposites $2,0$. Hence the second edge and the opposite of the
first are complete, violating the assumption at the middle vertex.

The only remaining lengths are $2,1,2,1$ cyclically, giving
$$
                      01,12,10,21 .
$$
The edge from the first to second vertex has name 0, and the edge
from the third to fourth has name 2. Thus the middle edge is
complete. In the opposite square the corresponding four vertex
names are $1,2,0,1$. The first and third edges there have names
2 and 1 respectively. Its middle edge must have name 0 or 2.
If 0 it makes the first edge complete, and if 2 it makes the third
edge complete. Both contradict the conclusion about the original
middle edge.

## Disjoint four-sets avoiding a specified point

Pair ten points and add $a$. Color the five-sets avoiding full
pairs with three names, disjoint sets getting different names.
**There are disjoint four-sets $T,U$ of paired points, taking at
most one per pair, such that the complements of $T$ and $U$ in
these eleven points each see all three names.**

Indeed the full transversals give the cube vertex names. Each
edge gives the name of its four common choices with $a$.
The opposite vertex is disjoint from these five-sets, as required.
Take the edges in the lemma and use their four common choices for
$T,U$, respectively. They are disjoint because the edges have
opposite vertices as endpoints. Every site in the two endpoint
palettes of the first edge avoids $U$, and conversely for the other
edge. The same proof works at every rank $k\ge2$ with $k$ pairs
and one extra point.

## Neighboring pairs with two five-point blocks

Use the [five-point complement problem](five-outside.md#result).
Write $P=ab$ for a robust pair, meaning that its exceptional triples
$G_P$ are nonempty with empty intersection. Let $A,B$ be the blocks
of its two repeated names, now both of size five by the
[nine-point exclusion](nine-blocks.md#theorem), $V=A\cup B$ and
$W=D\setminus V$. On $D\cup P$ these two names occur only on $A,B$
themselves. Suppose $Q=ac$ and $G_Q$ is nonempty with at most
one common point.

**Then $Q$ is robust and its two repeated names agree with those
at $P$.** We defer agreement of the exceptional names to the
[block argument](one-mark.md#finishing-the-five-point-complement).

Use the [exempt-point assignment](adjacent-pairs.md#a-single-exempt-point).
The same arguments show that when two names repeat at $Q$, both
blocks have size at least three and the lists share a name. Equal
lists exclude an exempt point. We only need to handle a single
repeat and two different lists.

With one repeat at $Q$, the exempt point $i$ exists, the block $G$
has size five and there is one free name $u$. The case of a repeat
common to $P,Q$ is excluded by the
[path through the exempt point](adjacent-pairs.md#agreement-of-the-exceptional-names).
Otherwise the two repeats of $P$ are singletons at $Q$, say at
$w_A,w_B$, since $u$ has no common point on $D+a$. Choose four
points of $G+i$ and add $c$. The name must be $u$. Take the
remaining two points of $G+i$ with $w_A,w_B,a$. Again the only
choice is $u$. The two singleton options are excluded by the
five-point blocks at $P$. The two sets are disjoint.

Suppose there are two different lists. Write $k$ for the common
name, $y$ for the other repeat at $P$, $x$ for the other at $Q$.
The name $x$ was free at $P$. A singleton of $P$ has
[only one common point](five-outside.md#two-repeated-names-at-a-pair)
on $D+a$. Let $G$ be the block of $x$ at $Q$.

Pair $V$ as in the [common-ground matching](adjacent-pairs.md#a-matching-on-the-common-ground).
Choose an edge in the block of $k$ at $Q$, which lies in its
five-point block at $P$. If $|G\cap W|\le1$, include an edge
of $G\cap V$. Include also an edge of the remaining five-point
block at $P$, which has at least three points still available
unless already covered. Complete arbitrarily.

On $V+a$ the five-sets avoiding full pairs have only the three
free names at $P$ other than $x$. Apply the disjoint four-set
lemma. Then $(D+a)\setminus T$ and $(D+a)\setminus U$ see all
of $C\setminus\{k,x,y\}$. Indeed $U+w$ must have its singleton
name for each $w\in W$, since the three free names are forbidden
by disjointness and $x$ is suppressed by the prescribed edge or
the two required points of $W$. The same applies to $T+w$.

Each of $T,U$ with one further outside point other than $a$ must
therefore use $k,x$ or $y$. With $b$ both have to use $x$, and
with $c$ both have to use $y$, by the two block assignments and
the matching. With either remaining outside point both must use
$k$, since each avoids the opposite four-set with $b$ or $c$.
This gives disjoint equal names, proving the assertion.
