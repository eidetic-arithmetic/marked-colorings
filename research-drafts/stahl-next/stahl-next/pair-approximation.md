# Approximating a color by pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Lemma

Let $F$ be a maximal intersecting family of five-sets on 39 points,
with no common point. Its **diversity** is the smallest number of
members missing a single point. If the diversity is greater than 68,
then

* with no transversal pair, $|F|\le9232$,
* with just one transversal pair, at most 7258 members avoid containing
  that pair.

Here a transversal is a set meeting every member. Both assertions
are checked by [pair_approximation.py](pair_approximation.py). The
estimates use only small integer loops. Run
`python3 -B pair_approximation.py`.

Here is the point for covering problems. If a point $x$ is missed by
at most 68 members, choose **one** of the missed members $R$. Every
member through $x$ contains one of the five pairs $xr$, $r\in R$.
We can buy five pairs and 68 individual incidences as an upper bound
for the class. These pairs need not be transversals. Charging 1850
per pair gives the following corollary for **every** class, using
[the other class bounds](five.md#normalization-and-capacities).
There is a list of pairs such that
$$
 1850\cdot\#\{\text{listed pairs}\}
 +\#\{S\in F:S\text{ contains no listed pair}\}\le9318.
$$
Use the true transversals for a triangle or a pair star with at
least two edges. For zero or one edge use either the lemma or the
five pairs above.

## Two counting rules

Write $V(m,k,p,D)$ for an upper bound on the number of vertex covers
of size $k$ on $m$ vertices with at least $p$ edges and maximum
degree at most $D$. Keep exactly $p$ edges. For $p>0$ a maximum
degree $d$ must be at least $\lceil p/k\rceil$ if a cover exists.
Include a vertex of degree $d$, or exclude it and take all its
neighbors. The edges incident with those neighbors number at most
$d^2$. Hence we may use
$$
 V(m,k,p,D)=\max_d\big[
 V(m-1,k-1,p-d,d)+V(m-1-d,k-d,p-d^2,d)\big]
$$
over $\lceil p/k\rceil\le d\le\min(p,D)$. Use zero for an
impossible size or $kD<p$, and $\binom mk$ when $p\le0$ and
$k\ge0$. In particular
$$
 V(37,4,9,4)=V(38,5,16,5)=68. \tag{1}
$$

For a nonempty family of nonempty sets of size at most $r$ with no
common point, its graph of transversal pairs has maximum degree at
most $r$. Indeed every neighbor of a vertex lies in a fixed member
missing that vertex. There are at most $r^2$ edges since they all
meet any fixed member.

If the family has at most $p$ transversal pairs, bound the number
of its $k$-element transversals by $H_r(m,k,p)$ as follows. Order a
first member and branch on its earliest point taken. Order a member
avoiding that point and branch on the earliest point taken there,
omitting previously excluded choices. With zero-based indices
$i,j$ there remain $s=m-2-i-j$ points. If the chosen pair is not
transversal, the remaining choices must meet a further member and
so contribute at most
$$
 \binom{s}{k-2}-\binom{s-r}{k-2}.
$$
Sum over $0\le i,j<r$, padding nonexistent branches, and add the
$p$ largest bonuses $\binom{s-r}{k-2}$ from the same array. A
transversal pair used at the second step follows a unique branch
as a two-element set. This justifies counting at most $p$ bonuses.
Write $H=H_4$. The routines are `covers` and `hit`.

## One transversal pair

Let the pair be $xy$. On the remaining 37 points the two links
using just $x$ or just $y$ are nonempty cross-intersecting families
of four-sets. Both have empty intersection, since a common point
produces another pair together with the opposite endpoint. Let
$p,q$ count the transversal pairs of the two links. Each link
covers its own transversal graph. Thus by (1), if either count
is at least nine, at most 68 members miss the opposite endpoint.
Otherwise the sum of link sizes is at most
$$
 \max_{0\le p,q\le8}
 \big[\min(V(37,4,p,4),H(37,4,q))
 +\min(V(37,4,q,4),H(37,4,p))\big]=7258.
$$
This is `one_pair`.

## Minimum transversal size at least four

If the minimum is five, branch on one point of a member disjoint
from the current prefix until five points have been chosen. Since
every member meets every other member, $|F|\le5^5$.

Otherwise fix a transversal $U$ of size four. Group members by
their **exact** intersection with $U$, called the trace. The
remaining parts live on 35 points. For a singleton trace $i$ they
must hit the remaining parts of the members avoiding $i$. The latter
have size at most four and no transversal pair, by minimality of
$U$. This gives $H(35,4,0)=1760$ per singleton.

For a pair trace the opposite family of remaining parts has no
common point, giving $H(35,3,16)=480$. Moreover the two triple
families at complementary pair traces cross-intersect. Within
either, the degree of a point is at most
$\binom{34}2-\binom{30}2=126$ by a member avoiding that point and
the pair trace. If both families have at least two members, take
two opposite triples meeting in $a\le2$ points. Meeting both uses
a common point or one point in each difference. Thus the size on
each side is at most $126a+33(3-a)^2\le297$. In all cases each
complementary pair contributes at most 594. Hence `four_cover` gives
$$
 4\cdot1760+3\cdot594+4\cdot35+1=8963.
$$

## Triple transversals without a common point

Suppose the minimum is three. The transversal triples form an
intersecting family, since maximality includes all extensions to
five-sets. Here we use the three patterns of
[Frankl–Wang, Proposition 2.2](https://arxiv.org/html/2605.08603).
For completeness, if two triples meet just at 1, write them as
$123,145$. A triple missing 1 gives either $235$ or $246$ up to
relabelling. If all intersections have size at least two, take
$123,124$. Avoiding 1 and avoiding 2 force $234,134$.

On the union of the chosen triples every trace has size at least
two. Let $h$ be the number of points outside this union. Enumerate
all subsets of the pairs hitting the chosen triples as the support
of the nonempty pair traces. There are at most seven candidate pairs.
The following bounds suffice for each support.

* A pair trace has at most $M=\binom h3-\binom{h-3}3$ members by a
  member avoiding that pair. If no disjoint pair trace occurs the
  avoiding member has at most two outside points, giving
  $L=\binom h3-\binom{h-2}3$.
* Two disjoint supported pairs together give at most $M+1$. Indeed
  their outside triples cross-intersect. If both families have at
  least two members, each has at most $L+h-2$ by hitting two
  triples. If one has at most $3(h-2)$ members this suffices.
  Otherwise each contains two triples meeting in at most one point,
  as at most $3(h-2)$ triples share a pair with a fixed triple.
  Hitting two triples meeting in $a\le1$ bounds the other side by
  $a\binom{h-1}2+(3-a)^2(h-2)$. The code compares the resulting
  sums with $M+1$ for $33\le h\le35$. Use the cheapest way to group
  the supported pairs into singles and disjoint pairs of pairs.
* A triple trace has at most $\binom h2$ members, or at most
  $\binom h2-\binom{h-3}2$ if disjoint from a supported pair.
  When there are six inside points, complementary triple traces
  together have at most $\binom h2$. Their two outside families of
  pairs have no disjoint cross-pair, so this follows by regularity
  of the bipartite disjointness graph between two copies of the pairs.
* Count all extensions of traces of size four and five.

The respective maxima in `three_cover` are 8485 for $235$, 8664 for
$246$, and 7173 for the four triples on four points.

## Triple transversals through a common point

Let $x$ belong to every transversal triple. Let $G$ have edges $ij$
when $xij$ is transversal. This is the graph of transversal pairs
of the members missing $x$, so $\Delta(G)\le5$. By (1) we can
assume $|G|\le15$, counting edges. Pick $ij$ with $i$ of maximum
degree $d$ and $j$ of degree $e$. Fix $U=\{x,i,j\}$. Write $A_v$
for outside four-sets at trace $v$, and $B_v$ for outside triples
at trace $U\setminus\{v\}$. Each $A_v$ is nonempty since the other
two points do not form a transversal.

The members of $A_v$ hit the family $C_v$ formed by the other two
$A$'s and $B_v$. This family has no common point, since it consists
of the outside parts avoiding $v$. Its transversal pairs extend
$v$ to transversal triples. Thus $C_i,C_j$ have no transversal
pairs. The graph of transversal pairs of $C_x$ is exactly the
$p=|G|-d-e+1$ edges away from $i,j$ and has maximum degree at most
$D=\min(4,d)$. Consequently
$$
 |A_x|\le H(36,4,p),\qquad
 |A_i|,|A_j|\le V(36,4,p,D),\qquad |B_x|\le V(36,3,p,D).
$$

The common intersection sizes of $A_x,A_i,A_j$ are respectively
$0,e-1,d-1$. Indeed each common point extends the complementary
trace pair to a transversal triple. For intersection size $c$, the
members of $B_v$ either hit the common intersection or hit the
family remaining after deleting these $c$ common points. The latter
has rank $4-c$ and empty intersection. The first two ordered choices
in the counting rule above give at most $(4-c)^2\cdot31$ triples
in this second case, zero if $c=4$. Hence
$$
 |B_v|\le \binom{36}3-\binom{36-c}3+31(4-c)^2.
$$
For $v=i,j$ the bounds on $|A_v|$ in order $c=0,1,2,3,4$ are
$$
 H(36,4,0),\quad H(35,3,16),\quad
 \binom{34}2-\binom{30}2,\quad 33,\quad 1.
$$
For $c=1$ the members of $C_v$ avoiding the common point have
empty intersection, since $C_v$ has no transversal pair. For
$c=2$ use one member of $C_v$ avoiding both points.

Add these six bounds, taking the smaller when there are two, and
$\binom{36}2$ for the full trace. Maximizing over
$1\le e\le d\le5$ and $0\le p\le16-d-e$ gives 9232 in `star`.
This finishes the lemma.
