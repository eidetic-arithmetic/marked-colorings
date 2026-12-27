# Four special points in the two-color problem

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Results

Take three intersecting families of $k$-sets on $2k+2$ points with
no marks. Call the families green, red and blue.

* For $k=5$, if green admits three distinct pairwise intersecting
  transversal pairs, at least **90** sites are missed. This includes three pairs through
  one center as well as the triangle. The disjoint majorities of
  sizes three, three and five attain 90. A second criterion
  uses [two common points of the double extensions](#a-pair-inside-the-doubles-at-twelve-points).
* For $k=4$, at least **27** sites are missed in each of the two
  cases below. This supplies both uses at ten points of the old
  three-layer argument. The claim about the 105 sites by themselves
  is false.

[Projecting onto three copies](#a-projection-when-all-four-positions-are-required)
proves both cases at ten without computation. The three-pair case
at twelve uses a separate integer flow calculation. Only the last
two colors are shifted. The [checker](four-roles.cpp) has no
solver dependencies.

## The two cases at ten points

The following hypotheses each suffice. Use a six-set $U$ and four
remaining points $x,y,a,b$.

1. Green has three distinct transversal pairs through one center.
2. Green has a transversal pair $a,b$. On the other eight points
   every triple with **both** its $a$ and $b$ extensions green
   contains $x,y$, and there are at least four such triples.

In either case, assuming fewer than 27 misses, every site in $U$
and every site extending a triple
of $U$ by **any of the four** remaining points can be required of
red and blue. For each pair $e$ in $U$ we can additionally require
one site of each of the following three kinds, writing $+$ for
disjoint union.
$$
 e+x+y,\qquad e+x+i,\qquad e+y+j,\qquad i,j\in\{a,b\}.
$$
These choices may vary with $e$ and may agree with each other as
indices. The 27-loss bound holds just on these tested positions.

Indeed, in case 1 label the center $b$ and the three leaves $x,y,a$.
If at most three green sites avoid $b$, deletion of $b$ already
gives $30-3=27$ misses by the [nine-point theorem](marked-nine.md).
Otherwise at least four distinct green sites use all three leaves
and one point of $U$. A site consisting of $b$ and three points of
$U$ cannot meet them all. The other required sites avoid $b$ and
do not contain all three leaves, taking $i=j=a$.

In case 2 every triple used with either $a$ or $b$ meets all
the doubly used triples, by comparing with the other extension.
Hence it meets $x,y$, since there are four distinct third points.
This excludes all the required single-point extensions from green.
The site $e+x+y$ avoids $a,b$. Neither $e+x$ nor $e+y$ is a doubly
used triple, so the other two required positions exist.

Case 2 is exactly what is needed in the
[common-point branch](six.md#if-the-double-triples-have-a-common-point)
when the remaining pairs also have a common point. Its lower bound
of four double triples follows from the
[auxiliary nine-point problem](six.md#double-occupancy).

## Three transversal pairs at twelve points

For a maximal intersecting family, transversal pairs always meet
pairwise. Indeed every extension of a transversal pair belongs to
the family by maximality, and disjoint pairs admit disjoint
extensions at this order. Hence to exclude a strict improvement one
may first enlarge each color to maximality and then count all of
its transversal pairs.

When three distinct pairs meet pairwise they form a triangle or
share a point. The [triangle projection](Projecting-Triples.md)
settles a triangle. In the latter case label the center $b$ and
the triple of leaves $T$. Write $U$ for the remaining eight points.
Let $H$ be the graph on $U$ whose edges $e$ have $T+e$ green.
Every green set avoiding $b$ has this form. Deleting $b$ and using
the [eleven-point theorem](Eleven-Sharp.md#theorem) gives at least
$100-|H|$ misses. Thus a strict improvement needs $|H|\ge11$.

Require of red and blue all sites avoiding $b$ that contain at most
two leaves. Write $f$ for their losses here. Also test $b+A$ for
every four-set $A$ in $U$, writing $h$ for red-blue losses on these.
Green can cover a tested $b+A$ only if $A$ meets every edge of $H$.
Thus $U\setminus A$ must span a complete graph in the complement,
which has at most 17 edges. By Kruskal–Katona there are at most
$\binom64+\binom23=15$ such four-sets, since
$17=\binom62+\binom21$. A strict improvement therefore requires
$$
             f\le89,\qquad f+h\le104.                         \tag{1}
$$
The placement of $H$ will no longer be needed.

## A pair inside the doubles at twelve points

Suppose $a,b$ meet every green member. On the ten remaining
points $V$ let $D$ be the four-sets $A$ for which $a+A$ and $b+A$
are both green. Suppose all members of $D$ contain $x,y$ and
every four-set used with at least one of $a,b$ meets $x,y$.
Then the loss is at least **90**.

In fact, take $U=V\setminus\{x,y\}$. As at ten points red and
blue are required on all bare five-sets in $U$ and all extensions
of four-sets by one of the special points. For each triple $e$
of $U$ we can again require the three positions $e+x+y$, $e+x+i$,
$e+y+j$ for some $i,j\in\{a,b\}$. The first avoids $a,b$ and
neither $e+x$ nor $e+y$ can be a double. The bound holds on
these positions alone.

Here are useful bounds on $D$ without the single-extension
hypothesis. Suppose the loss is at most 89. Then $|D|\ge11$.
Indeed keep the red and blue families on $V$ and add one fresh
point. Extend any four-set by this point in a color for which
there is no disjoint member on $V$, whenever possible. The old
misses and the four-sets admitting neither color total at least
100 by the [eleven-point theorem](Eleven-Sharp.md#theorem).
Each of the latter costs at least one miss in the original problem
unless it is a double.

If all doubles contain $x,y$, write $H$ for their remaining pairs
on $U$. A single-extension trace avoiding $x,y$ must meet every
edge of $H$, so its complementary four-set spans a clique in the
complement of $H$. There are at most 15 such traces by the same
shadow calculation as above. In particular when $|D|\ge23$ there
are none, since fewer than six edges remain in the complement.

## Testing the red-blue positions

In both ranks retain a single color at each red-blue covered
position. Write $Q$ for the positions consisting of an ordinary
$(k-1)$-set $A$ in $U$ and one of the four special points. The
other tested positions form blocks indexed by $(k-2)$-sets $e$
of $U$. A block has the bare $k$-set $U\setminus e$ and three
extensions of $e$ by two special points. Use the two groups of size two for both
double-extension tests, including the rank-four center test. For
the rank-five center test take the three pairs in $T$.

For one color, collect the special points used by that color at
some $A$ disjoint from $e$. In the two-pair test let $t,u$ count these in
$\{x,y\}$ and $\{a,b\}$ respectively. In the leaf test use $T$ and
$\{b\}$ respectively. The following number $p(t,u)$ counts a
lower bound on how many of the three extensions cannot have this
color.
$$
\begin{array}{c|ccc}
 & u=0 & u=1 & u=2\\ \hline
 \text{two pairs} & t & t+1 & 3\\
 \text{three leaves} & t & 3 & -
\end{array}
$$
For two pairs each of $x,y$ used rules out the extension using
the other point and an index in $\{a,b\}$. Either index rules out
$e+x+y$, and both together rule out every extension. For three leaves
each leaf used rules out the opposite pair, and $b$ rules out all.

If the two color prices are $p,q$, the block loses at least
$\min(p,q)$ positions. Using only one color on the three extensions
gives this immediately. Using both loses the bare position and at
least $\max(0,p+q-3)$ extensions, which also suffices for
$p,q\in\{0,1,2,3\}$. Count the actual losses on $Q$ and just this
lower bound on every block. For three leaves the block prices contribute
to $f$.

## A projection when all four positions are required

Here is a short proof of the two-pair test in any rank $k\ge3$.
The loss is at least three times the minimum for two intersecting
$(k-1)$-families on $2k-1$ points. At rank four this gives
$3\cdot9=27$. Indeed on seven points a star-contained triple
family leaves the second color alone on ten complementary pairs.
Otherwise two nonstars have at most 13 members each by
Hilton–Milner, leaving at least $35-26=9$. At rank five use the
[nine-point theorem](marked-nine.md) to get $3\cdot30=90$.

Add a fresh point $z$ to $U$ and prepare three red-blue colorings
of the $(k-1)$-sets there. At each $A$ in $U$ we will give the
first $r(A)$ colorings to red and the last $s(A)$ to blue, with
$r(A)+s(A)\le3$. Each number must be at most its color's number
of appearances on the four extensions of $A$. If $j$ of those
extensions are covered, we can achieve $r(A)+s(A)\ge j-1$ while
using neither color on both $A$ and its complement.

Indeed a color appearing at least twice cannot occur on the
complement at all. If any such colors occur, retain only these
appearances, trimming the total to three if needed. This discards
at most one. Else the only case requiring a choice is a single
appearance of each color. Keep one of them. Neither color can
appear twice opposite, and if the opposite side also needs a
choice use opposite colors. In all other cases without repeated
colors take zero. Complementary pairs are the only disjoint
pairs on this ordinary layer.

Now $z+e$ can be served in every coloring except those with
both a red and a blue ordinary set disjoint from $e$. Since the
red indices are initial segments, at most $p$ colorings have
any such red set. Indeed $p(t,u)\ge\min(3,t+u)$, and each
individual red count is bounded by both three and $t+u$.
The blue indices are final segments with the same bound using
$q$. Thus at most $\min(p,q)$ colorings lose $z+e$. Choices
through $z$ never conflict with each other. On $A$ the three
colorings together lost at most $3-(j-1)=4-j$. Summation proves
the assertion.

This proof needs no symmetry of the pair choices $i,j$ and
poses no restriction on their dependence on $e$. The flow
argument below is needed when some of the four positions can
be paid by the third color, as in (1). For the two-pair test
the same flow calculation also gives independent checks at
both ranks.

## Shifting the single-point extensions

Apply [opposite shifts](Opposite-Shifts.md#opposite-shifts) on $Q$
only. The two color assignments remain disjoint from each other
as families and each remains intersecting. First shift within each
of the two groups of special points to completion. For each color
and each $A$, its indices in either group now form an initial
segment in its preferred order. On a block each group count is the
maximum of the counts on the $A$ disjoint from $e$. Thus neither
price increased. This step does not require symmetry of the
selected pair extensions.

Now perform opposite shifts within $U$, preserving the initial
segments. We check that the sum of block bounds cannot increase.
For a block fixed by the transposition the counts are unchanged.
For two exchanged blocks and one color let $v,w$ be their old
vectors $(t,u)$. After shifting, one vector is at most $v\wedge w$
and the other is at most $v\vee w$, taking coordinatewise minima
and maxima. Indeed, in the block containing the preferred ordinary
point, any disjoint witness using the less preferred point had to
have its mate present. A witness using neither works for both.
For the other block a new witness comes from one of the two old
blocks. The directions reverse for the other color.

The table is increasing in both coordinates and obeys
$$
 p(v\wedge w)+p(v\vee w)\le p(v)+p(w),
$$
since the increment in $t$ is nonincreasing in $u$. Thus each
color's price sum does not rise. Write $p_1,p_2$ and $q_1,q_2$
for the old prices. The new sum of the two block bounds is at most
each of
$$
 p_1+p_2,\quad q_1+q_2,\quad
 \min(p_1,p_2)+\min(q_1,q_2).
$$
For the last bound use the smaller-vector block for each color,
which are opposite blocks. The minimum of these three bounds is at
most $\min(p_1,q_1)+\min(p_2,q_2)$, as required. Shifting within
$U$ to completion therefore preserves any strict improvement in
the relaxed problem. For three leaves it leaves $h$ unchanged.

For a fixed $e$ the largest counts in the red order now occur
together at the first $k-1$ points of $U\setminus e$. For blue
use the last $k-1$. These are the only two ordinary sets the
block test needs.

## The integer check

Run with assertions enabled.

```sh
g++ -O3 -std=c++17 -Wall -Wextra four-roles.cpp -o /tmp/four-roles
leancap-run /tmp/four-roles
```

Pass argument `4` for just the ten-point check.

At each $A$ use four Boolean membership variables per color in
positions 0 through 3, in that color's preferred order within each
group. Impose the initial segments, all ordinary adjacent shifts,
and exclusion of the opposite color at the same position. For
complementary $A,A'$ forbid same-color memberships at different
special points. For three leaves it suffices to forbid the second
leaf or the center against the first leaf on the opposite side,
in both directions, by the initial segments. If $A$ is coordinatewise
below its complement, using two indices of one group in red on
the complement forces those two also on $A$, impossible. For blue
reverse the roles. The checker inserts these consequences directly.

At each $A$ use three more indicators, numbered 4 through 6.
Membership at index 0, 1 or 2 forces the corresponding indicator.
Membership at index 3 forces all three. Set the rest false.
The number set is then exactly $p(t,u)$ for the counts at $A$.
For each block charge one for every indicator true at both of
its specified red and blue sets. This counts at most the smaller
price. The indicators need not be initial segments for two pairs.

Let $w$ be a positive integer. A missing position costs $w$ except
that the special center position for three leaves costs one. Use
weight $w$ also on each charged indicator pair. For two pairs take
$w=1$ and budget 26 or 89 at ranks four or five respectively.
For three leaves take $w=2,1,16$ in turn with
respective budgets $89(w-1)+104$, since the tested cost is at
most $wf+h$ for the original coloring in (1).

Use the two literals of every Boolean variable as graph vertices.
An assignment places its true literals with the source and its
false literals with the sink. For an implication $u\Rightarrow v$
put in both arcs $u\to v$ and $\neg v\to\neg u$. These have
capacity 100000 for hard constraints, enough to exceed all the
budgets. For a charged pair use the implication from one indicator
to the negation of the other with capacity $w$ instead. Thus a
violated implication costs twice its capacity. To charge a false
membership of price $c$, put in arcs from the source to its positive
literal and from its negative literal to the sink, of capacity $c$.
A forced literal uses the same rule with hard capacity.

Every position has two potential memberships and at most one true
membership. Charging false memberships therefore adds a fixed
baseline of $\binom{2k-2}{k-1}(3w+1)$ before doubling. A flow
larger than twice the budget plus twice this baseline excludes
every assignment on the branch. Otherwise use the residual graph
to select a literal and check both truth values. The selection
rule does not affect validity. Only the flow inequality closes a
leaf. The two-pair checks use 133 and 9,523 nodes respectively. The
three-leaf check uses 2,265 nodes.

## Why the fourth point matters

In the old 105-site question, take $U=\{0,\ldots,5\}$ and three
special points $6,7,8$. Order triples $A$ of $U$ by increasing
$\sum_{i\in A}2^i$. Give red the first $r(A)$ special indices and
blue the last $s(A)$, with the following digit strings.
```text
r  22222220002220000000
s  01111111111111111113
```
Add each two-special site to red if it meets every red site, or
else to blue if it meets every blue site. These additions cannot
conflict with each other. This gives 41 red and 45 blue with only
19 misses. In particular a monochromatic complementary split in
one layer does allow a split of the other color elsewhere.
The following independent check verifies the counterexample.

```python
from itertools import combinations

triples = sorted(combinations(range(6), 3), key=lambda a: sum(1<<i for i in a))
red, blue = set(), set()
for a, r, s in zip(triples, "22222220002220000000", "01111111111111111113"):
    red.update(frozenset((*a,i)) for i in range(6,6+int(r)))
    blue.update(frozenset((*a,i)) for i in range(9-int(s),9))
for e in combinations(range(6), 2):
    for p in combinations(range(6,9), 2):
        z = frozenset(e+p)
        for color in (red,blue):
            if all(z & y for y in color):
                color.add(z)
                break
assert (len(red),len(blue),len(red|blue)) == (41,45,86)
assert all(x & y for color in (red,blue) for x,y in combinations(color,2))
```
