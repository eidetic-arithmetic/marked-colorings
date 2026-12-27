# Pair-transversal bounds survive arbitrary restrictions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $F$ be a maximal intersecting family of four-sets on a finite
ground, with no common point. Retain any $m\ge9$ points $U$. Count
the pairs **in $U$ meeting every member of the original $F$**, and
write $t$ for their number. The actual restriction $F[U]$ satisfies
$$
 |F[U]|\le C_t(m),\qquad
 (C_0,C_1,C_2,C_3,C_4)=
 \left(13m-69,\ \binom{m-2}2+9m-52,\ K-\binom{m-7}2,\ K,\ M\right)
$$
where $K=3\binom{m-3}2+m-3$ and $M=\binom{m-1}3-\binom{m-5}3+1$.
All extensions of the retained pairs inside $U$ are actual members.
If any maximal intersecting completion on $U$ with no common point
acquires a new pair transversal, the bound improves by at least four.
The pairs form a star or a triangle if nonempty. A triangle forces
the whole restriction.

This lets us charge both the capacity of a class and its forced
members using just the pairs known to survive from the larger ground.
The two estimates must apply to the same family. A completion alone
can introduce pairs whose extensions were never paid.

## The unrestricted bounds

First take $U$ equal to the original ground. Use the
[pair classification](../stahl-four/pair-prices.tex). Every extension
of a transversal pair belongs to the maximal family. Two disjoint
pairs could be extended disjointly, and a set missing a star center
must contain every leaf. Thus four pairs force a Hilton–Milner
family. For zero, one and three use respectively
[Frankl–Wang, Theorem 1.9](https://arxiv.org/pdf/2605.08603#page=3),
the [unique-pair bound](../stahl-four/twelve-one-mark.tex) and
[Han–Kohayakawa](../stahl-four/structural.tex). A maximal family
with one exception at some point would have four pairs.

Here is a slightly sharper two-pair bound. For $9\le m\le13$
the [closed-link test](three-loss.md#recognizing-a-transversal-before-restriction)
with gap $\binom{m-7}2$ rules out sizes $C_2+1$ through $K$.
At nine the lower endpoint is 51, above the zero-pair bound 48.
All five checks are included in [the replay](retained_pairs.py).

For $m\ge14$ use the same graph as in the pair classification.
Let $x$ have leaves $a,b$, leaving $N=m-3\ge11$ vertices. Members
missing $x$ have the form $ab+e$, where the edges $e$ make a graph
$B$ with no common vertex. The additional members through $x$ have
the form $x+T$, where $T$ is a triple covering $B$. At least one
such triple exists, else $ab$ is another transversal. We show that
the number of edges plus covering triples is at most $4N-10$.

* Every vertex of degree at least four belongs to every covering
  triple. With three such vertices the bound is $3N-6+1$. With two
  it is $(2N-3+3)+(N-2)$, since a third vertex of a cover meets
  all remaining edges. With one it is $(N-1+6)+(2N-5)$ by a
  remaining edge.
* Otherwise there are at most nine edges by a covering triple. If
  the edges intersect pairwise they form a triangle, giving
  $3+(3N-8)$. Two disjoint edges alone give $2+4(N-4)+4=4N-10$.
  A third edge joining the two eliminates at least $N-4$ triples
  by choosing the two opposite endpoints. A third edge using a
  new point leaves at least two choices of one old endpoint per
  edge avoiding it. Each choice eliminates at least $N-6$ triples
  with third point outside the old edges. Thus a third edge always
  eliminates at least seven triples, enough even with nine edges.

Adding the $(m-3)^2$ extensions through $xa$ or $xb$ gives $C_2$.

## Charging each new pair

By [restriction with diversity one](nonstar-ten.md#restriction-while-preserving-diversity)
a maximal completion $B$ on $U$ with no common point exists. All $t$
pairs remain transversals of every such completion. Indeed any member
avoiding one would be disjoint from some extension of that pair in
$U$. Let $q$ be the number of pairs in $B$.

Order the $q-t$ new pairs arbitrarily. Each has an original witness
disjoint from it. That witness uses at most three points of $U$,
since it cannot belong to $F[U]$. Extend the pair in $U$, avoiding
the witness. For each earlier new pair also avoid a point of it
outside the current pair. For the pair with $i$ predecessors this
gives at least $\binom{m-5-i}2$ members of $B$ missing from $F[U]$,
disjoint as lists for successive pairs. Hence
$$
 |F[U]|\le C_q-\sum_{i=0}^{q-t-1}\binom{m-5-i}2 .
$$
Subtracting the right side from $C_t$ gives zero at $q=t$.
For $q>t$ the ten differences are affine in $m$, with the following
values and slopes at nine.

| $t$ | $q=1$ | $q=2$ | $q=3$ | $q=4$ |
|---|---|---|---|---|
| 0 | 4, 1 | 7, 3 | 7, 3 | 5, 1 |
| 1 | | 6, 3 | 8, 4 | 7, 3 |
| 2 | | | 5, 2 | 6, 2 |
| 3 | | | | 4, 1 |

This proves the theorem. Run `leancap-run python3 -B retained_pairs.py`.
