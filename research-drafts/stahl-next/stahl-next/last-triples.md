# At most one surplus point at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) at fifteen
points, use maximal classes and assign each large class, of
size above 726, to a maximum-degree point. **At most one point
receives more assignments than its weight.** Together with
[the unpaid mark](paid-fifteen.md#result), this leaves at least
six small classes, and at least seven if no point has a surplus.

We already know [at most two surplus points](low-fifteen.md#result).
With two, say $S=\{x,y\}$, there are
[exactly five unit marks](unit-surpluses.md#result), and $x,y$
each receive two assignments. Every large class is assigned
to a mark. The [four-leaf exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark)
now applies to **each** large class. Furthermore, when two
classes have a common triple each through all their exceptions
at the same unit center, these triples must be equal or disjoint.

Run `leancap-run bash replay-last-triples.sh` after the
[two-surplus tests](unit-surpluses.md#result). The replay checks
a matching bound and filters the remaining center comparisons.

## Two matching bounds

On twelve points prescribe two triples. Allow $q$ four-sets,
counting all eight extensions of each, and $a$ individual
five-sets, with repetitions. Some perfect matching hits both
triples and retains at most nine entries in the following cases.

* $q=3,a=8$, with three of the sites assigned one to each
  four-set and each meeting its four-set in at least three points.
* $q=4,a=4$, provided the two triples are equal or disjoint.

As in [the mixed-list test](mixed-lists.md#choosing-a-pool), a set
is hit if it contains a matching edge and retained otherwise.
Use the pools of matchings hitting both triples and retaining
zero, one or two of the four-sets. Each retained four-set costs
four. The [checker](last_triples.cpp) tries the nonempty unions
of these pools, testing whether the sum of the maximum retention
frequencies for the sites is strictly less than the sum of the
remaining budgets $10-4i$ for matchings retaining $i$ four-sets.
It also accepts immediately if the site count alone is less
than the budget on some matching.

The canonical enumeration of four-sets and then triples gives
53,748 comparisons on 30 lists at $q=3$ and 661,508 on 317
lists at $q=4$. Only one comparison, at $q=3$, needs the
frequency refinement restricting the three assigned sites to
the specified intersections.

## Three remaining comparisons

Write $j$ for the number of small classes and call a point
unpaid if its weight exceeds the number of its assignments.
There are $j-4$ unpaid points, each a unit. Of the 742 remaining
comparisons for five units, keep only totals obtainable from
the last four rows of the [large-class table](two-surpluses.md#charges-before-choosing-a-center),
separately on $S$ and away from it. The first three rows
would have exceptions through a four-set.
The [filter](last_triples.py) uses all three charges and both
loss counts for this test.

Here $(a,q)$ counts the allowances from $S$ alone. Charge
$1001-|F|$ for each class $F$ on fifteen points. The extra
budget is for the sum of small charges **above $275j$**.

| $j$ | $(a,q)$ | Extra budget | Large classes off $S$ |
|---:|:---|---:|:---|
| 6 | $(6,3)$ | 138 | One with two exceptions |
| 6 | $(4,4)$ | 118 | One with two exceptions |
| 7 | $(4,4)$ | 58 | None |

In the first row the four classes at $S$ have three long lists
and one three-site list. In the other rows all four lists are
long. Each long list gives one four-set and one extra site
meeting it in at least three points by
[the tail graph](projection.md#longer-lists). This allowance
persists on restriction. If a four-set disappears, one may
pad by a four-set inside the extra site if it survives.
If only the extra site disappears, pad by a site meeting the
given four-set in at least three points.

## Where small classes can be centered

Call a small class medium if its charge is at most 329.
By [the size-672 bound](wide-fifteen.md#theorem) a medium
class is inside a triangle or has a center at which all
exceptions contain a triple up to two outliers. For charge
at most 304 use one outlier. At charge at most 281 use
either a triple with no outlier or at most three sites.

Every such center, including each vertex of any triangle,
must be unpaid. Otherwise delete $S$ and that center,
the large classes assigned there and the medium class.
If the center is in $S$, pad by deleting an ordinary point.
The remaining twelve points have three names above the
remaining mass. Indeed the two surplus assignments save two
names and the medium class saves a third. Thus
[ten losses are necessary on every matching](ten-losses.md#theorem).
The large lists cost $(a,q)$ and at most two further sites.
For a triangle prescribe its opposite pair. For the other
classes prescribe the triple with up to two outliers.
A trace that disappears can be replaced arbitrarily.
The [mixed-list table](mixed-lists.md#theorem) permits nine
or seven sites with the pair and fifteen or eleven with the
triple, respectively at three or four four-sets. This
contradicts the required ten retained losses.

At an unpaid point we may instead delete **two** classes
centered there, again leaving three names above the remaining
mass. No large class is assigned there, so we need only $(a,q)$
from $S$ beside these two lists. The following are impossible.

* In the first row, two classes each having a triple with
  at most one outlier. Use the first matching bound above.
* In the other two rows, two classes of charge at most 281
  outside triangles. For two triples with no outliers use
  the second bound, by the equal-or-disjoint rule on the
  original fifteen points. If a triple disappears its whole
  list disappears and we can repeat the other prescription.
  With one or both lists of at most three sites instead, use
  the mixed-list table for one or zero triples, respectively,
  which permits eleven or eighteen sites at $q=4$.

## Counting off the unpaid points

Replace the large classes by stars with the stated losses.
Delete $S$ and all unpaid points. The small classes have
ordinary demand on eleven points for $j=6$ or ten for $j=7$.
Allow all large exceptions on this ground. Each four-set now
costs at most seven or six sites respectively.

For $j=6$ a medium triangle is impossible since only two points
are unpaid. Each medium class contributes at most
$\binom82+2=30$ sites. With at most one small class outside
the medium range the total is at most $5\cdot30+210=360$
by Erdős–Ko–Rado. The required count is at least
$462-4-4\cdot7-2=428$. Thus exactly two small classes
are outside the medium range, since three cost at least
$3\cdot55>138$ extra. The four medium classes share two
possible centers.

* With extra budget 138 these four have at most 28 extra in
  total. Each costs at most 303, so any two at one center
  have at most one outlier apiece. This was excluded above.
* With budget 118 they have at most eight extra. At least
  three cost at most 281. Two must have the same center,
  again impossible.

For $j=7$, each medium triangle contributes nothing since all
its vertices were deleted. Each other medium class contributes
at most $\binom72+2=23$. The required count is at least
$252-4-4\cdot6=224$, so exactly one class lies outside
the medium range by the extra budget of 58. The six others
have at most three extra in total. Hence among them there is
at most one nontriangle per unpaid center. The total capacity
is now at most $126+3\cdot23<224$ by complementary pairs.
This final contradiction proves the result.
