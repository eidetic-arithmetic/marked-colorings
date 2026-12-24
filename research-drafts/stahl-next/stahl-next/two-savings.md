# The exact cost of saving two colors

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

Suppose the theorem fails and minimize the loss $D$ among failures,
then the order and then the mass. Complementary pairs cost at least
two losses apiece at eight points. Elsewhere fill any star-contained
color to a star, then consume a mark there or restrict away from
the point, contradicting minimality. Enlarge all classes to maximal
nonstars.

Use the [order and weight calculation](radius-core.md#residue-three)
with $b=n-8+W$ and loss budget 69. Specifically, test
$$
 \binom n4 + W\binom{n-1}3 - bM_n\le69,\qquad
 M_n=\binom{n-1}3-\binom{n-5}3+1.
$$
At $W=0$ the excess over 69 has positive forward differences of
orders zero through four at 37. Each mark increases the left side.
From 13 to 36 also use the two pair-price tests, replacing 2600
by 6900 in the required bill. These tests use just the local bounds
on each family. The upper bounds on mass are as follows.

| $n$ | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---|---|---|---|---|---|---|---|---|
| $W$ | 1 | 2 | 2 | 2 | 2 | 1 | 1 | 0 | 0 |

At eighteen use the [unmarked neighborhood price](neighborhood-price.md#no-marks).
The leaves in any star of transversal pairs must still be independent,
since otherwise the class could be replaced by a full star and removed
without increasing loss. Now $48D\ge18\cdot4925-10\cdot7928>48\cdot69$.
Thus $n\le17$, $W\le2$ and $b\le9$.

The [center argument](center-loss.md#a-forced-loss-at-each-neighbor)
applies unchanged. Indeed a drop of $e_x+1$ Hilton–Milner classes and
$x$ preserves the two-name saving. Hence a marked center carries at
most its weight in such classes since $4e_x>W$. At an ordinary center
$D_x=0$. If it carried two such classes, drop both along with the
center and put one class back. The loss before putting it back
is at most $D+2$. Only equality matters since one missing incidence
can always be restored. At equality two distinct deficient sets must
meet. Otherwise their total demand is at most four plus $W$, whereas
$D+2\ge8$ by the [five-loss bound](four.md#theorem) after adding
a spare color. Give the new color to both sets for a contradiction.

Remove all $o$ ordinary Hilton–Milner centers with their classes,
and consume marks to remove the $j$ marked Hilton–Milner classes.
The $k=b-o-j$ other colors have diversity at least two, so can be
completed on the remaining ground to maximal families of diversity
at least two by the [restriction lemma](nonstar-ten.md#restriction-while-preserving-diversity)
when $m=n-o\ge8$. For $m\ge10$ this gives $k=m-8+w$ colors with
$w=W-j$ units and loss at most $69+9-k$. We show they require
at least $70+9-k$.

## Small remaining grounds

Here take $m\le9$. If $W>0$, first stop at nine points, retaining
all marked classes. The loss there is at most $69+n-9$, while
the $1+W$ nonstar restrictions supply at most $53(1+W)$, leaving
at least $73+3W$. Thus only $W=1,n=16$ is possible, and both
classes must have size 53 with no excess. They were Hilton–Milner
already since the regular restrictions have size at most 51.
If both centers are ordinary, an ordinary four-set through both
centers and meeting both exceptions belongs to both colors. Such
a set exists by using an ordinary point from each exception and
padding if necessary. The two exceptions are intact since otherwise
size 53 is impossible. Hence one center is marked and $m=8$, $j=1$.

At $m=8$ we have either this case or the unmarked case. Count
deficits on all core four-sets and all sets consisting of one
ordinary center and a core triple. There are no regular colors.
On the core the marked class, if present, supplies at most 35,
exactly the size of a star. On the second collection it supplies
at most the extra marked demand. Indeed its exception avoids the
ordinary centers by the [neighbor argument](three-loss.md#what-survives-deletion).
Each ordinary class can help beyond its own star only at its
exception. If the exception is counted here, a disjoint core triple
exists, so the class also misses a counted site of its star.
Summing gives at least 70 losses. In the unmarked case $m<8$ is
impossible by the number of colors.

For $m=9,W=0$ let $F$ be the actual restriction of the one regular
class. At size at most 45 even all ordinary exceptions leave
at least $126-45-8>69$ losses in the core. Otherwise count the
core sites outside $F$ and the sets consisting of one center and
a core triple disjoint from some member of $F$. The regular color
is absent throughout. For an ordinary exception counted here, at
least five core points lie outside it. Among any five core points
some triple is disjoint from a member of $F$. Otherwise all members
would take at least three of those points, giving at most
$\binom53\cdot4+\binom54=45$. Each counted exception therefore
costs its own class a counted star site. This leaves at least
$126-|F|\ge75$ losses.

## The regular colors

For $10\le m\le17$ each class has size at most
$K_m=3\binom{m-3}2+m-3$. Directly use
$\binom m4+w\binom{m-1}3-kK_m$ whenever this gives the required
bound $70+9-k$. This settles $w=2$ and $w=1,m\le12$.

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
