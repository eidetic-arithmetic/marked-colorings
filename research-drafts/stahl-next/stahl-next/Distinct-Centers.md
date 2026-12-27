# Two more losses on the nine-by-three split without marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Let $U,K$ have sizes nine and three. On the positions $A+i$
with $A$ a four-set of $U$ and $i\in K$, suppose two intersecting
colors miss exactly **92** positions. With a third arbitrary
intersecting color the total loss on this layer and the neighboring
$(3,2)$ layer is still at least **90**. Consequently a strict
improvement on 90 without marks would require at least four
occurrences of each color on every such layer, by the cases
[90](Odd-Split.md#allowing-an-arbitrary-extra-color) and
[91](Layer-Defect.md). See also the [seven-by-five split](Two-Defects.md).

## Projecting with distinct centers

Choose just one of the two labels wherever both occur.
A color at $A$ is strong if it occurs at least twice among the
three extensions, and weak if it occurs once. For each ordered
pair $s,t$ of **distinct** points of $U$, project the colors
to $U$. Keep all strong memberships, and keep weak memberships of
the first color at rows through $s$, of the second at rows through
$t$. Each projected family is intersecting, since two occurrences
of a strong color can avoid the index of any other occurrence,
and weak memberships retained in the same color share a point.

Among rows with no strong color, let $z,a,b$ be the counts with
zero, one and two weak colors. Let $c$ count the lost positions
on rows with a strong color. Thus $3z+2a+b+c=92$. Projected loss
averages $z+5a/9+5b/18$, using $5\cdot4/(9\cdot8)$ for missing
both weak colors. Call a projection good if it misses exactly
30 sites. By the [nine-point theorem](Nine-Inverse.md#the-classification)
other projections miss at least 31, so the number $g$ of good
projections satisfies
$$
         g\ge 72(31-z-5a/9-5b/18)=24+8a+4b+24c.            \tag{1}
$$

Good projections never use both colors at a row. Thus $g$ is
at most 72 minus twice the size of the pair shadow of the $b$
four-sets. For $b=0,1,2,3,4,5,6$ the minimum shadow sizes by
Kruskal–Katona are $0,6,9,10,10,10,13$. Comparison with (1)
gives $b\le5$ and $a+b\le6$. At $a+b=6$ either $b=0$ and
all projections are good, or $b=5$ and $g=52$. In the latter
case the shadow has size ten, and the five four-sets lie on five
points. Indeed two distinct four-sets in this list must overlap
in three points, since otherwise they alone use at least eleven
pairs. Their shadow on five points omits just one pair. No
further four-set can use a new point. Thus the good projections
are exactly those avoiding simultaneous centers in these five
points. In both cases every point occurs in each role in some
good projection.

## All good projections agree

First, any two distinct families that occur in
[nine-point equality pairs](Nine-Inverse.md#the-classification)
differ on at least six sites.

* For different sizes this follows from the sizes 51 and 45,
  and equality in the difference would imply strict containment,
  impossible by maximality.
* At size 51 a triangle has point degrees 36 and 16. The
  centered form has degrees 46, 26 and 16 at its center,
  leaves and other points. These degrees identify the family,
  and distinct values differ by at least ten.
* At size 45 use the description by a triangle $T$, six other
  points $V$, and ten chosen triples there. This includes any
  five-point majority by taking the ten triples on its five
  points. Degrees are 10 on $T$ and $10+3m_x$ on $V$, where
  $m_x$ counts chosen triples through $x$. Any degree change
  requires at least three removals and three additions. With
  identical degrees, if four points have degree 10 both families
  are the same five-point majority. Otherwise $T$ is fixed and
  every changed triple changes three sites, with at least one
  removal and one addition.

Two good projections can differ only on the $a+b$ rows with
weak colors alone. Indeed the strong memberships are fixed, and
in good projections they preclude any second label. Thus a change
requires $a+b=6$, in which case every point occurs as a good
center for either color. This excludes any weak occurrence on a
row with a strong color. If the first color changes, all six rows
must have a weak occurrence of that color. Its size on each good
projection is the number of its strong rows plus the degree of
its center in these six four-sets. The size must be constant
since a difference of sizes requires more than six changes.
The degrees would therefore be equal on nine points, impossible
with sum 24. The same applies to the second color.

Fix the resulting pair $F,G$. Each row counted by $b$ would
force both center tests to have fixed outcomes over the good
projections. There are at most 20 ordered pairs of distinct
centers with any given two outcomes, contradicting (1). Thus
$b=0$. Each row counted by $a$ that occurs in the fixed pair
forces its color's center to lie in that row. Then $g\le32$
and (1) gives $a=1,c=0$. Finally a weak occurrence of a color
absent in the fixed pair at that row requires a disjoint witness
in the corresponding family by maximality. Every such witness
must itself have just one occurrence in that color and hence be
one of the retained rows counted by $a$. Consequently either
all memberships of the pair are strong or just one membership,
at a row $C$, occurs only once. In particular **all 90 positions
above the 30 misses are still missed**.

## How many witnesses survive

If every membership is strong there are no other occurrences,
by the preceding witness argument. The pair is copied with two
distinct memberships removed at two different rows.

In the other case the two actual losses are at $C$. A weak
occurrence not in the fixed pair can only lie at a row having
$C$ as its unique disjoint witness for that color. We record
all such possibilities.

* For a triangle of size 51, an outside site has at least
  three disjoint witnesses, using two remaining triangle points.
  For the centered 51, if the outside site contains the center
  it avoids all leaves, so one can take all leaves and either
  of two remaining ordinary points. Otherwise take the center,
  one remaining leaf and any two of the other three available points.
* For the smaller family of the centered pair, a majority on
  five points, there are at least two witnesses using three
  remaining majority points.
* In the triangle pair the smaller family takes the bare
  four-sets of $V$ and all one-point extensions of the chosen
  triples of $V$. A row of the larger family taking all of $T$
  allows five bare witnesses. A row taking two points of $T$
  and an ordinary pair $P$ allows the bare $V\setminus P$
  and an additional witness for each chosen triple inside it.
  Hence a unique witness here requires $C=V\setminus P$ and
  no chosen triple inside $C$.

Thus only in this last case can other memberships have been
lost without costing a missing position. Such losses can affect
at most three rows of the larger family, namely the three ways
to use two points of $T$ with the fixed $P=V\setminus C$.

## Matching despite two deletions

Use the [matching of misses to blocked triples](Nine-Inverse.md#a-distinct-obstruction-for-every-miss).
For every $i\in K$, match $A+i$ to $R+(K\setminus\{i\})$
where $R$ is the matched triple disjoint from $A$. We need
both colors to have witnesses disjoint from $R$ still present
at index $i$. In the centered case there are three witnesses
per color, as in the [single-deletion argument](Layer-Defect.md#the-matching-tolerates-one-missing-witness).
In the triangle case there are six for the larger color, of
which at most three can have been affected.

For the smaller color in the triangle case, a matched triple
uses one point of $T$ and an ordinary pair $P$. The witness
$V\setminus P$ is accompanied by at least two more whenever
a chosen triple lies inside it. Thus we need to match the ten
chosen triples to distinct contained pairs avoiding at most two
forbidden pairs. Each forbidden pair meets every chosen triple.

For at most eight triples the
[shadow sizes](Nine-Inverse.md#a-distinct-obstruction-for-every-miss)
give at least two more pairs than triples. For nine triples
with shadow of size ten, all lie on five points. For ten triples
with shadow of size at most eleven the same holds. Indeed, if
the shadow uses all six points its minimum degree is two or
three, since each edge is in a triangle. Deleting a minimum
degree vertex leaves at most nine or eight edges respectively
on five points, giving at most seven or five triangles. Even
adding back one or three triangles gives at most eight. On five
points a pair misses precisely one of the ten triples. Thus at
most one pair of the shadow can be forbidden in the case of
nine triples, and none for ten. Hall's theorem now gives the
required matching.

Every repair by the third color still forbids that same color
at its distinct matched position. The two old colors have
surviving disjoint witnesses there, proving the claim.
