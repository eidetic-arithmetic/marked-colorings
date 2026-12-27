# At least one unpaid mark on fifteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Consider a [minimum-mass first failure](heavy.md#theorem) on
fifteen points. Use maximal intersecting classes and assign each
large class, of size above 726, to a point of maximum degree.
Write $j$ for the number of small classes and $s$ for the number
of points receiving more assignments than their weight.

**At least one point receives fewer assignments than its weight.**
Equivalently $j+s\ge7$. In particular $j\ge7$ with no surplus
and $j\ge6$ with one surplus.

Indeed there are [at most two surplus points](low-fifteen.md#result)
and each receives just one extra assignment. With $6+W$ classes
the unfilled units total $j+s-6$. For two surpluses use
[the four-class exclusion](four-small.md#theorem). We handle
the case $s\le1$, $j+s=6$. All marks are units apart from
[at most one double](doubles-fifteen.md#result).

Replace the large classes by full stars and erase the surplus
point when present. Every surviving mark is paid exactly. Thus
$j$ classes must supply ordinary demand on $9+j$ points, up to
sites in the large exception lists. We show one cycle makes all
those sites unstable. Schrijver's theorem then requires $j+1$
colors on the stable sites.

## Five groups of three sites

Suppose fifteen five-sets on fifteen points are partitioned into
five groups of three, each group sharing some pair. They can
all be made unstable.

Choose one such pair per group. A repeated pair leaves only
nine sites beside this pair, covered by the [linear forest
schedule](five.md#a-general-cycle-lemma). If three pairs form
a linear forest, start with them and add edges for the six
remaining sites. At most eight edges precede the last step.
Reserve the first of the six additions to avoid crossing its cut.
This is possible with just three preceding edges, and saves the
one crossing needed for the last addition.

Otherwise the five pairs are distinct and any two meet, since
a third distinct edge could always join two disjoint edges in a
linear forest. Thus the pairs have a common point $x$, as a
pairwise intersecting graph other than a star has at most three
edges. Every site contains $x$. Join $x$ to two uniformly chosen
other points. On average
$$
                    15\binom{10}2/\binom{14}2<8
$$
sites are still unhit. Some two edges therefore leave at most
seven sites. Extend this path by the same schedule, reserving
the first addition for the last if necessary.

## Charging the lists

Run `leancap-run bash replay-cycle-cover.sh 6` and
`leancap-run python3 -B paid_fifteen.py`. The [checker](paid_fifteen.py)
uses the distributions from [the surplus count](low-fifteen.md#result)
and the [original charges and trace options](triple-fifteen.md#schedules-with-at-most-one-surplus-point).
Spend at most 3003, paying 275 per small class and 125 per
Hilton–Milner class. Allow each Hilton–Milner exception as
a separate site. At a double mark exclude the common four-set
option for the actual intersection, by [repair](repair.md#exceptions-through-a-common-trace).

For the other large classes keep the undominated rows in order
of lower charge, upper length and lower common intersection
size. Keep separately the three-point intersections of length
at least five, which allow one four-set plus one site. At a
given charge, using a smaller common intersection and a greater
length only weakens the basic options of using a trace or paying
individually. The table includes length four with three common
points, where two four-sets also suffice. Try all multisets of
these rows within the budget.

| Maximum weight | $s$ | Distributions | Forest | Seven pairs | Five groups |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 30 | 5203 | 0 | 1 |
| 1 | 1 | 165 | 60065 | 1176 | 0 |
| 2 | 0 | 12 | 4113 | 0 | 0 |
| 2 | 1 | 77 | 121027 | 1763 | 0 |

The forest column includes [nine arbitrary four-sets](doubles-fifteen.md#nine-four-sets-in-a-cycle),
using a four-subset for any individual site when needed. With
one surplus the other comparisons have a split into $a$ sites
and $q$ four-sets with $a+3q\le20$, covered by the shorter
[seven-pair calculation](paired-fourteen.md#theorem). Without
a surplus the only remaining comparison is exactly the five
groups above. This exhausts the distributions.
