# Complementary pairs with a prescribed color

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A pair inside the doubles suffices

On twelve points take three intersecting five-families, called
green, red and blue, without marks. Suppose a pair $a,b$ meets
every green site. A four-set outside $a,b$ is a **double** if
both its extensions by $a,b$ are green.

**Theorem.** If two fixed points $x,y$ lie in every double, at
least **90** sites are missed. Single extensions are arbitrary.

This removes the hypothesis on the single extensions in the
[four-point test](Four-Roles.md#a-pair-inside-the-doubles-at-twelve-points).
It also handles three transversal pairs through a center $b$.
Take $a$ to be one leaf. Every double contains both other leaves.

For equality, take green to require either all three points of
$\{x,y,a\}$ or $b$ and at least one of those three. Take red and
blue to be strict majorities on disjoint blocks of sizes three and
five in the remaining eight points. The misses use two of $x,y,a$,
one point of the three-block and two of the five-block, giving
$3\cdot3\binom52=90$.

In particular, after enlarging to maximal families, a strict
improvement requires at most two transversal pairs per color,
by this result and the triangle projection. At any transversal
pair at least 11 doubles are required and their common
intersection has size at most one.

## A weighted inequality at rank four

Fix eight ordinary points $U$ and a ninth point $z$. In a partial
red-blue coloring of the four-sets, like-colored sites must meet.
Call the sites $A$ in $U$ outer and the sites $z+e$ inner. Write
$D$ for the total uncolored count. A color is available on $A$
if $A$ meets all its inner triples $e$. Partition the outer sites
into complementary pairs.

* If $m$ pairs are empty on both sides, then
  $3(D-30)\ge m$. Moreover $m\ge3$ implies $D\ge32$.
* Suppose on $m$ designated pairs exactly one side is colored,
  and it is red. Require red to be available on **both** sides
  of each of them. Then $3(D-30)\ge\min(12,m)$.
  Replace 12 by 15 if at most three inner triples are red or
  any inner site is uncolored. The assertions hold with the
  colors reversed as well.

Here and below disjointness of the families as lists of sites is
imposed by keeping just one color on each covered site.

### Proof by opposite shifts on the inner triples

Fix the inner coloring. Let $L$ be its number of uncolored
sites plus the minimum outer loss. For a pair with available
color masks $a,b$, the minimum $c(a,b)$ is two if both masks
are empty, one if just one is empty or both are the same
singleton, and zero otherwise. Write $u,s$ for the numbers of
pairs with both masks empty and with both masks the same
singleton respectively. In the first assertion
$D\ge L+(m-u)_+$. In the second $D\ge L+(m-s)_+$, since on a
designated pair with some additional availability there is a
way to cover both sides.

Perform [opposite shifts](Opposite-Shifts.md#opposite-shifts)
on the two inner triple families. The three quantities
$$
                  L,\quad 3L-u,\quad 3L-s
$$
cannot increase. Indeed each local cost decreases weakly on
enlarging the available masks. In a transposition of ordinary
points, availability of red on outer sites contains the result
of shifting red availability toward the same preferred point.
A disjoint inner witness at a site containing the preferred point
either avoids both transposed points or, if it contains the
other, has its mate present as well. Such a witness would have
ruled out both original sites. On the opposite site a witness
comes from at least one original site. Fixed sites keep their
availability. Blue has the reverse direction.

Thus it suffices to sort each color bit. For two exchanged outer
sites their complements exchange in the reverse direction. The
[check of all $4^4$ mask choices](weighted_outer.py) compares
the old and sorted sums of each of the three local costs.
It also checks monotonicity on enlarging the masks.

At termination the red inner triples form an order ideal in
coordinatewise order, and blue in the reversed order of point
labels. List ideals by including the first undecided triple in
lexicographic order or excluding it and everything above it.
This gives 2,431 ideals. On all 1,780,179 disjoint ordered pairs
the checker establishes
$$
 L\ge30,\qquad 3L-u\ge90,\qquad
 3L-\min(12,s)\ge90.
$$
It gives the last bound with 15 under the indicated size conditions,
and excludes $(L,u)=(31,3)$. In particular these inequalities also
hold before shifting. For the capped expression use that it is the
maximum of $3L-s$ and $3L$ minus the cap.

For the exclusion, if $3L-u=90$ it remains 90 at every step.
Each individual pair of exchanged complementary pairs has
nonincreasing costs for $L$ and $3L-u$. On those two pairs the
empty count can drop by at most two, so preserving $3L-u$
forces preservation of $L$ there. Hence $(31,3)$ cannot arise
before shifting either. Together with the two bounds for $D$
this proves all assertions.

## The green exceptions

Assume a strict improvement. There are at least 11 doubles by the
[auxiliary eleven-point problem](Four-Roles.md#a-pair-inside-the-doubles-at-twelve-points).
On the eight points $U$ outside $x,y,a,b$ let $H$ have as edges
the pairs left after removing $x,y$ from doubles. Any four-set
$A\subset U$ with a green extension by $a$ or $b$ covers every
edge of $H$, by comparing it with doubles using the opposite
index. There is at most one such extension. We need the
following three facts about the four-set covers.

1. There are at most 15, by taking complements and counting
   four-cliques in a graph with at most 17 edges.
2. If there are at least 13, all covers contain a fixed pair.
   Indeed all four-cliques in the complement lie on six vertices
   in this case. Delete a vertex of minimum degree, at most four.
   If its degree is three, the clique count is at most
   $1+9=10$ by Kruskal–Katona on the remaining 14 edges.
   At degree four use $4+6=10$ on the remaining 13 edges.
   Thus its degree is at most two and no four-clique is lost.
   On seven vertices the same argument applies since the minimum
   degree is still at most four. For the first fact use the
   Kruskal–Katona count $\binom64+\binom23=15$ directly.
3. If opposite four-sets are both covers then $H$ is bipartite
   across that split. There are at most six covers in total.
   The checker counts covers for each choice of 11 of the 16
   crossing edges. There cannot be two such splits, since two
   distinct balanced splits have at most
   $1^2+3^2=10$ common crossing edges.

## Three projections with the extra positions retained

Use the [four special points](Four-Roles.md#testing-the-red-blue-positions).
For each ordinary triple $e$, test the bare site $U\setminus e$
and three extensions
$$
                e+x+y,\quad e+x+i,\quad e+y+j
                 \qquad (i,j\in\{a,b\}).
$$
Choose $i,j$ so all four positions are unavailable to green.
The first two avoid the green pair. Neither $e+x$ nor $e+y$ is
a double. Also test the
four extensions of every ordinary four-set $A$ by one special point.
Keep a single red or blue label where possible. Write $j_A$ for
the number of its labeled extensions, and $g_A=1$ if green pays a
further extension, zero otherwise. Only a cover of $H$ can have
$g_A=1$. The actual losses on these four extensions are
$4-j_A-g_A$.

On the nine points $U+z$ form three partial red-blue colorings.
Provisionally put red on $A$ in the first $r_A$ colorings and
blue in the last $s_A$, using their actual extension counts.
When $j_A=4$, discard one occurrence to leave a total of three,
discarding a singleton color first if present. Thus the provisional
outer losses at $A$ are at most $4-j_A-g_A$, with one unit to
spare if $j_A<4$ and $g_A=0$.

Assign $z+e$ in each coloring a color unused at all disjoint
ordinary sites, whenever possible. This test uses the entire
**provisional** lists. As in the
[three-copy projection](Four-Roles.md#a-projection-when-all-four-positions-are-required),
the total inner loss across the colorings is bounded by the
actual block losses. Indeed, each color is seen at disjoint
ordinary sites in at most its maximum provisional count, by
nesting. This is at most its block price, since the price is
at least the smaller of three and the number of distinct special
indices used by the color over those sites. The block loses at
least the smaller price.

### Removing the conflicts

A color occurring on both sides of an ordinary complementary pair
must occur just once on each side, with the same index, by
intersection. If still provisional on both sides, it conflicts
only in coloring 1 for red and 3 for blue. Both sides have
$j_A<4$ by the trimming rule. Erase one occurrence per conflict
to obtain proper colorings. In the affected coloring the color
remains available on **both** sides from the inner assignments.
The outer positions of that coloring on this pair now have just
the one retained label.

If there is only one conflict, use a spare unit first. The erasure
can exceed the pair's actual cost only if both sides have $g=1$.
For two conflicts erase opposite sides for the two colors. The
pair has exactly two provisional occurrences per side and is
empty in coloring 2. The cost beyond actual losses is at most
the number of sides with $g=1$.

Let $m$ count the two-conflict pairs on which at least one side
has $g=1$. There are at most 15. Let $\delta$ count pairs with a
conflict and both sides having $g=1$. Thus $\delta\le1$. If $D_i$
are the resulting losses, and $D_*$ the original loss, then
$$
                       D_1+D_2+D_3\le D_*+m+\delta.          \tag{1}
$$

## Paying for every erasure

On the $m$ pairs we can use the prescribed-color inequality for
red in coloring 1 and blue in coloring 3, and the empty-pair
inequality in coloring 2.

For $m\ge13$ we justify the full cap of 15 in both extreme
colorings. In each pair designate a side with $g=1$. All these
sides contain the same two points $v,w$ by the cover bound.
Each inner red triple in coloring 1 must cross every such split,
since red remains available on both sides. Of the 15 four-sets
through $v,w$ at most two are undesignated. A triple containing
$v,w$ lies in five of those 15, and a triple avoiding them misses
three, so neither is possible. A triple with just one of $v,w$
uses a pair among the other six that must give an undesignated
four-set. Thus there are at most four inner red triples.
If exactly four and all inner sites are colored, no outer site
can have blue available. Indeed its complementary four-set would
have to contain four red triples. These cannot be all the triples
in a four-set, since each meets $v,w$ exactly once. In this case
there are at least 35 outer misses. In every other case the
larger-cap inequality applies. The same reasoning works for blue
in coloring 3.

Consequently each $D_i$ is at least $30+\lceil m/3\rceil$.
If $\delta=0$ this suffices. If the pair counted by $\delta$
has only one conflict, use that additional pair in the corresponding
extreme coloring. There are at most six covers in this case, so
the cap of 12 suffices. Summing the three inequalities gives
at least $90+m+1$ by integrality.

Finally, if that pair has two conflicts, $1\le m\le5$ by the
six-cover bound. For $m\ne3$ we have
$3\lceil m/3\rceil\ge m+1$. At $m=3$ the empty-pair improvement
gives $D_2\ge32$. Thus in all cases (1) implies $D_*\ge90$,
a contradiction.

Run `leancap-run python3 -B weighted_outer.py` with assertions
enabled for the two finite checks.
