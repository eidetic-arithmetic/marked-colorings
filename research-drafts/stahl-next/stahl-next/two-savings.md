# The exact cost of saving two colors

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $n\ge8$ and give each four-set $S$ demand $1+e(S)$ for arbitrary
nonnegative integral point weights of total mass $W$. With $n-8+W$
intersecting families the minimum total deficit is **70**.
Equivalently, at fold $4q-3$ with extra weights of mass $w$ it takes
exactly 70 individual incidence losses to use only $qn-8+w$ names.
For this version add $q-1$ to every point weight.

In particular the maximum union of $n-8$ intersecting families of
four-sets is $\binom n4-70$. For equality leave eight points aside
and use the stars of all the other points. Add one star per mark.

## What this gives for a single saving

For $n-7+W$ classes with loss $D\le26$, write $D_x$ for the loss
through $x$. Each color must have at least $70-D\ge44$ members at
which its deletion raises the loss. More generally, take any $h$
points $X$ leaving at least eight points, and any $h+e(X)+1$ colors.
Deleting the points and those colors leaves a two-color saving, so
the selected colors have at least
$$
 70-D+\sum_{S\cap X\ne\varnothing}\text{loss}(S)
$$
members counted with multiplicity outside $X$.

In particular **any $e_x+2$ colors have at least $44+D_x$
exceptions at $x$ in total**. At an ordinary point at most one
color can have 21 or fewer exceptions. Up to order 17 a three-leaf
star of transversal pairs has at most 13 exceptions at its center,
since they contain all three leaves. Thus two such centers cannot
coincide at an ordinary point. Three at a unit mark are impossible
as well. The same test includes four-leaf stars. A triangle has
$\binom{n-3}2$ exceptions at each vertex, since the other two
vertices may be extended arbitrarily away from the first. The
center rule does not apply to triangle vertices.

## Reduction for the theorem

Suppose loss at most 69 is possible. Choose the least such order,
then least mass. At eight points the complementary pairs already
cost 70. Otherwise no class lies in a star since we could fill it,
then consume a unit at its center or delete the unmarked point.
Enlarge the classes to maximal nonstars.

Use [the two safe pair tests](Multiple-Loss.md#two-safe-tests-on-the-pairs)
with $a=8$. In particular the weighted price is used on ordinary
points only. This corrects the preliminary reduction that charged
marked extras even on the whole ground, where a second forced
pair could supply such an extra. The size test and independent-set
test on the whole ground here are separate. The [replay](two_savings.py)
gives the following upper bounds, retaining also the minimum
number of Hilton–Milner classes for each pair $(n,W)$.

| $n$ | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|
| $W$ | 1 | 2 | 2 | 3 | 3 | 3 | 3 | 2 | 1 |

Each ordinary Hilton–Milner center has no loss through it.
Otherwise deleting it and its class costs at most one exception
and saves at least one loss. Two classes there are impossible.
Delete both with the point and restore one class. If the loss
before restoration is 70 or 71, two distinct deficient sites
meet, since disjoint sites have total demand at most
$\lfloor(n-1)/4\rfloor+W$. Restore both with one class.
If it is less than 70 any restoration suffices.
At a mark $x$ at most $e_x$ such classes occur by
[the neighbor inequality](center-loss.md#a-forced-loss-at-each-neighbor).
Indeed the same argument at this loss threshold would give
$4e_x\le W$ in case of an excess, impossible at mass at most three.

## At most three exceptions survive

Delete any $o$ ordinary Hilton–Milner centers and their classes
leaving $m=n-o\ge9$ points. Four of their exceptions cannot
survive. Otherwise the four-set of the corresponding centers is
missed by their classes, yet needs and receives an incidence.
Delete these four points and five colors, taking those four
classes and one covering the four-set. At most four losses are
added. On $n-4\ge9$ points this is a three-color saving, requiring
[126 losses](Multiple-Loss.md#theorem). Consequently the restricted
loss is at most $69+\min(o,3)$.

## Small remaining grounds

Stop at nine points if possible. All remaining restrictions have
size at most 53 by [preservation of diversity](nonstar-ten.md#restriction-while-preserving-diversity)
and Hilton–Milner. The loss is at least
$126+56W-53(1+W)\ge73$, impossible. Thus we delete all ordinary
centers with $m\ge10$ remaining.

Let $j\le W$ count the marked Hilton–Milner classes and put
$k=m-8+W-j$. The $k$ other classes are called regular and can
be completed to maximal classes of diversity at least two by
the same restriction lemma. Put
$$
 M_m=\binom{m-1}3-\binom{m-5}3+1,\qquad
 K_m=3\binom{m-3}2+m-3 .
$$
The necessary capacity test before removing the marked classes is
$$
 \binom m4+W\binom{m-1}3-jM_m-kK_m\le69+\min(o,3).
$$
Replace these $j$ classes by stars at their original centers and
consume the corresponding marks. This leaves $w=W-j$ units and
loss at most $69+\min(o,3)+j$. Use capacity once more with just the
$k$ regular classes. The loop in `bounds` checks all $m,j$ satisfying
these tests and $o+j$ at least the initial minimum Hilton–Milner count.

## The regular colors

For all survivors $m\le17$ and $w\le1$. The loss allowance is at
most $69+9-k$ except as covered by these three additional lower
bounds, checked by the same regular-color count below.

| $m$ | $w$ | Required loss |
|---|---|---|
| 14 | 0 | 74 |
| 14 | 1 | 73 |
| 15 | 0 | 73 |

For $w=0,m\ge14$ and $w=1,m\ge13$ use the two counts of
[the core lemma](../stahl-four/core.tex) on the $u=m-w$ ordinary
points. The local types are zero to three pairs in a star, or
a triangle. Use the [local capacities](four.md#finite-calculation)
$C_t$ and allowances $R_t$ for members avoiding all pairs, taking
$R_t=0$ for a triangle. For each type try every possible number
$a$ of pairs avoiding marks. With one mark these are $0,t-1,t$
for a nonempty star and $1,3$ for a triangle. Let $F_t$ count
the members forced on the ordinary points by these $a$ pairs.
Use the independent-four-set lower bound $P$ from the core lemma
for the graph of these pairs, splitting triangles into stars of
sizes two and one. Its proof allows repetitions. The loss is at
least the larger of
$$
 P-\sum R_t,\qquad
 \binom m4+w\binom{m-1}3-\sum C_t+
 \left(\sum F_t+P-\binom u4\right)_+ .
$$
Indeed independent sites require members off the pairs, and
the forced memberships fit on at most $\binom u4-P$ unit sites.
All multisets of types and pair counts give the required bound.

## The overlap of a new group of pairs with earlier edges

It remains to check $10\le m\le13,w=0$. Group the transversal
pairs by color. If a group has $t=0,1,2,3$ pairs, the respective
size caps are
$$
 13m-69,\qquad \binom{m-2}2+9m-52,\qquad K_m-g,\qquad K_m .
$$
Use [Frankl–Wang](eleven.md#all-large-nonstars), the
[unique-pair bound](../stahl-four/twelve-one-mark.tex) and the
[closed-link check](three-loss.md#recognizing-a-transversal-before-restriction)
with $g=3,6,10,15$ in order. A group of three can be a star or
a triangle.

Let $B_m(t,e)$ be the lower bound below on the number of four-sets
containing both a pair of a new group of size $t$ and one of $e$
distinct earlier edges. Use $0\le e\le3(m-9)$. Start with $te$,
making these exceptions.

| $m$ | $t$ | Values of $e$ | Replacement bounds |
|---|---|---|---|
| 12 | 2 | 9 | 17 |
| 12 | 3 | 8, 9 | 23, 24 |
| 13 | 1 | 11, 12 | 10, 10 |
| 13 | 2 | 10, 11, 12 | 19, 19, 19 |
| 13 | 3 | 9, 10, 11, 12 | 26, 27, 27, 27 |

Here is the enumeration proving the bounds. On the support $X$
of the new group, any shared edge already gives $\binom{m-2}2\ge te$.
Otherwise enumerate the old edges inside $X$ among the unused
pairs. For each outside vertex record its old neighbors inside
$X$. Choose the multiset of these neighborhoods with total size
at most $e$ less the inside count. This determines all overlap
sites with three or four points in $X$. With two points inside,
fix an outside pair. Each new edge meeting either of its two
neighborhoods gives one overlap. Adding the outside pair as an
old edge adds just the remaining new edges, independently for
each outside pair. Take the cheapest additions up to budget $e$.
The program grows nonempty neighborhoods in sorted order, ignoring
branches where the crossing edges alone already attain all needed
bounds.

Order the groups by nonincreasing size. With no repeated pairs,
each group wastes at least $B_m(t,e)$ memberships, with $e$ the
sum of preceding sizes. Repeated pairs only improve this estimate.
Delete all but one copy of each. The union of the forced sites
is unchanged. Each deleted copy decreases the total forced size
by at least $\binom{m-4}2$, using extensions outside the support
of its group. In the same group order the sum of the bounds
drops by at most $3(k-1)$ per deletion, since the differences
in the two coordinates are at most $e$ and $t$ respectively.

At $m=13$ with five groups of three, add five to this bound.
A duplicate gives at least $\binom92-12\ge5$ spare. Otherwise two
groups share a point since their supports have total size at least
15. Put these two first. Their forced intersection has size at
least 14 instead of 9. Fix the first star or triangle and try
every second one sharing a point. The four minima for star-star,
star-triangle, triangle-star and triangle-triangle are 14, 21, 21
and 37.

Adding the resulting excess bound to $\binom m4$ minus the sum of
the size caps gives the following minima over the group sizes.

| $m$ | 10 | 11 | 12 | 13 |
|---|---|---|---|---|
| Loss bound | 77 | 78 | 78 | 75 |
| Required | 77 | 76 | 75 | 74 |

This proves the theorem. Run `leancap-run python3 -B two_savings.py`
from this directory to replay [all counts](two_savings.py).
