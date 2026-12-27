# What six marks would force on the one-mark columns

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In any remaining minimum-mass first failure at sixteen with six
units, take maximal classes and assign the large ones at maximum
degree. Then there are at least **three large classes centered
at marks with four common leaves**. At most two large assignments
are ordinary and at most nine classes are small.

At least **nine of the thirteen names** must occur on sites having
exactly one mark. In particular the six marked facets have **at
most four names in common**, even allowing slack on every facet.

There is also a quantitative constraint. Choose any three of the
indicated four-leaf classes and any three mark columns avoiding
their centers. Among the other ten names **any five** together
supply at least **33** incidences on these three columns.

## Counting the assignments

Use [the marked HM exclusion](Lower-Six-Block.md#theorem).
Let $j,r,a$ count small classes, surplus assignments and ordinary
HM classes as in [the profile computation](Lower-Units.md#exhaustion).
Let $o$ count ordinary large assignments and $t$ count marked
large assignments with four common leaves. The $o$ ordinary
centers are distinct by the same two-class deletion as in
[the six-mark proof](Lower-Six-Block.md#which-centers-are-available),
which used only $j\ge5$ and the total number of classes.

Start with the nonnegative six-unit profiles with no marked HM.
For $a\le o\le r$ and $0\le t\le13-j-o$, delete prefixes of
the ordinary assignments with HM first. For $0\le i\le o$ and
$m=16-i$, the room before additional costs is at most
$$
 (m-9)\binom{m-1}4-\binom m5+\min(i,a)+12(i-a)_+
 -jJ_i-(a-i)_+H_i-(o-\max(i,a)+t)B_i-(13-j-o-t)D_i .
$$
Here even ordinary non-HM classes are priced at only the four-leaf
rate, with twelve losses on deletion. Require the
[additional small-class costs](Lower-Units.md#original-and-projected-bills)
on each prefix. The table gives the least $t$ allowed by these
inequalities. A dash means no profile, as for all omitted rows
and columns.

| $j$ | $o=0$ | $o=1$ | $o=2$ |
|---:|---:|---:|---:|
|5|4|3|5|
|6|4|4|–|
|7|4|4|–|
|8|3|4|–|
|9|4|3|–|

## Three columns against five colors

Let $V$ have ten points. On the sites $X+i$ for four-sets $X$
of $V$ and three labels $i$ outside $V$, **any five intersecting
families leave at least 54 units of positive shortfall against
demand two**.

For one family let $A$ consist of rows using the name at least
twice and $U$ of rows using it at all. Every row in $U$ meets
every row in $A$, since two uses give a choice of labels.
Thus $a=|A|\le84$ by Erdős–Ko–Rado. If $U$ has no common
point, $a\le75$. Indeed otherwise Hilton–Milner on $A$ gives
a common point, and a row in $U$ missing it excludes
$\binom53=10$ of the 84 possibilities for $A$.

The four-shadow of the complements of $A$ is disjoint from $U$.
Thus with $K(a,6,4)$ the Kruskal–Katona shadow bound, total uses
are at most
$$
 |U|+2a\le210+2a-K(a,6,4).
$$
The maximum through 75 is 234, and through 84 it is 252.
Run `python3 -B lower16_six_columns.py` for
[both maxima and the table](lower16_six_columns.py).

Enlarge each family whose rows have a common point to a full
row star, allowing the same for empty families. Total demand is
$1260=5\cdot252$. With at most two stars there is a gap of at
least $3\cdot18=54$. With three there is a gap of 36 and at
least $3\cdot7=21$ further units wasted on rows containing all
three centers. With four or more stars even four waste at least
$3\cdot26=78$ by the [convexity count](Lower-Six-Block.md#a-diagonal-bound-on-ten-points).
This proves the shortfall bound without any assumption on how the
families are used elsewhere.

## Applying the shortfall

The three chosen four-leaf classes contribute at most seven
incidences each on the specified columns. Every use is off its
center, hence contains all four leaves. Four ordinary leaves give
at most three sites, one chosen marked leaf gives at most seven,
and all other cases give none. Of the remaining ten colors, any
five leave at least 54 units for the rest. This proves the stated
$54-21=33$ lower bound. Thus at least six of the ten are present.

Each chosen class itself appears on some one-mark column, since
at least one of its leaves is ordinary by
[the choice lemma](ordinary-paths.md#a-choice-at-six-marks).
The center and that leaf meet every member, so all extensions of
the pair belong to the class by maximality. This brings the total
to at least nine. Finally any name common to the six facets meets
every facet in every member and cannot serve on any one-mark
column. At most four names remain available for that purpose.
