# The two surplus points must both be marked

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Take a [minimum-mass first failure](heavy.md#theorem) at fifteen.
Assign every large class, of size above 726, to a maximum-degree
point. There is [at most one double mark](doubles-fifteen.md#result).
Assume [two points have a surplus](low-fifteen.md#result), one
large class above their weight at each. **Both are marked, all
large centers are marked, and no large class is Hilton–Milner.**
Here are the eight remaining distributions. The entries for the
units are the numbers of large classes assigned there, including
zeros. Write $j$ for the number of small classes.

| $j$ | At the double | At the units | Remaining comparisons |
|---:|---:|:---|---:|
| 5 | — | 22110 | 558 |
| 6 | — | 22100 | 174 |
| 7 | — | 22000 | 10 |
| 5 | — | 221110 | 2 |
| 5 | 1 | 2211 | 3 |
| 6 | 0 | 2211 | 1 |
| 5 | 3 | 2110 | 21 |
| 6 | 3 | 2100 | 1 |

The proof uses a class's possible centers on several grounds.
The charges on each ground must pay for **all** the small classes.
A triangle must pass the deletion test at each of its three
vertices. Different grounds may use different centers and even
different descriptions of the same class.

## Charges before choosing a center

Use the [large-class comparisons](middle-fifteen.md#the-two-deletions-at-fifteen)
with $j\ge5$ by [the four-class proof](four-small.md#theorem).
Write $S$ for the two surplus points. Combine assignments on
$S$ into group $U$, and those outside into $V$. For $y\notin S$
let $d_y$ be its weight minus its assignment count. Then
$d_y\ge0$ and $\sum d_y=j-4$.

Each comparison records the three lower charges on fifteen,
fourteen and thirteen when the center survives, and two loss
allowances, individual sites and four-sets. The first row is
Hilton–Milner. A strict center can use only the last four rows.

| Exceptions | 15 | 14 | 13 | Sites | Four-sets |
|---|---:|---:|---:|---:|---:|
| One | 125 | 69 | 34 | 1 | 0 |
| Two with common four-set | 180 | 103 | 53 | 2 | 0 |
| At least three with common four-set | 200 | 117 | 62 | 0 | 1 |
| Two others | 215 | 123 | 63 | 2 | 0 |
| Three others | 235 | 137 | 72 | 3 | 0 |
| Four others | 255 | 151 | 81 | 4 | 0 |
| At least five others | 255 | 151 | 81 | 1 | 1 |

For thirteen, if all exceptions survive use
[the thirteen-point charges](large-thirteen.md#the-cost-of-each-group-of-exceptions)
and the [retained center argument](fifteen-weights.md#charges-after-deletion).
With two exceptions meeting in at most three points at least
$2\cdot35-5=65$ four-sets are forbidden at the center. A lost
exception forbids at least 70, and without a common four-set
at least 90 are forbidden. Indeed if one lost exception leaves
a four-set, an exception missing one of these four points forbids
at least $\binom63$ further sets through that point. At most
eight extensions of one four-set can survive off the center,
or nine entries with one outlier.

For each group add the five columns, trying all multisets of
allowed rows. Discard totals over 3003 after including $275j$.
Denote the two groups' loss columns by $(a_U,q_U),(a_V,q_V)$
and their sum by $(a,q)$. On any $m$ points a four-set costs
at most $m-4$ individual sites. When we need the row totals at
one point $y$ of $V$, allow every choice leaving the difference
achievable by the other points together.

Use [the deletion charge](surplus-fifteen.md#charging-a-deleted-set)
with these improved charges and loss counts. Retain the
Hilton–Milner corrections for marked centers. Compute budgets
for the sum of the $j$ small charges over the minima $275,163,85$
respectively on fifteen, after deleting one surplus point, and
after deleting both. For the middle budget take the better
(smaller) bound of the two deletions. When several splits of
$U$ give the same five totals take the **largest** of those
middle budgets. Require nonnegative budgets throughout.

## The center descriptions

In [two_surpluses.py](two_surpluses.py) the table `TYPES`
lists a minimum charge, an upper bound $g$ on exceptions, a
trace size $k$ and an outlier allowance $b$. For a triangle
allow the opposite pair at each vertex, with $b$ members outside
the triangle. With no trace use just $g$. The last row on each
ground imposes only the stated charge. The sources are as follows.

* [Projection](projection.md#theorem) gives the first rows on
  restriction above triangle size. Up to three exceptions always
  admit a triple with two outliers.
* [Thirteen points](wide-thirteen.md#theorem) gives the rows
  through charge 117. A triangle with one outlier costs at least
  $495-405+20-1=109$. At charge at most 105 a family in the
  lower range with $g\ge17$ uses a common triple, with at most
  $\binom92=36$ extensions.
* [Fourteen points](wide-fourteen.md#theorem) gives the rows
  through 212. A common triple allows at most $\binom{10}2=45$
  exceptions.
* [Fifteen points](wide-fifteen.md#theorem) gives the rows through
  329. At [charge at most 340](four-small.md#charge-340), the
  proof gives at most twenty exceptions, a triple with at most
  three outliers and at most 56 exceptions, or a triangle with at
  most three outliers.

Apply the descriptions from each ground separately on the common
thirteen points off $S$. If a center has disappeared, substitute
any point. For a triangle restore the number of distinct vertices
to three arbitrarily. Every surviving member originally using two
triangle vertices still uses those two. A lost trace leaves only
its outliers.

## When centers coincide

If $1+d_y$ small classes can all use $y$, delete these classes,
the points $S\cup\{y\}$ and the large classes centered there.
The remaining palette has three colors above the remaining mass,
so [every matching needs ten losses](ten-losses.md#theorem).
For each small class count all its $g$ exceptions, or use its
trace and $b$ outliers. Reject when for every possible large
allowance at $y$ some choice of descriptions gives one of the
following.

1. The [mixed matching table](mixed-lists.md#theorem) absorbs
   the additional sites and four-sets while hitting every trace.
2. With no trace the [six-list bound](six-centers.md#a-matching-lemma)
   applies. Count one list per large class and group the small
   exceptions by fours.
3. With one triple the [five-list bound](triple-lists.md#theorem)
   applies, leaving two arbitrary additional sites before grouping
   by fours.

In particular a single small class at $d_y=0$ must escape this
test. With $j=5$ also test a single class at $d_y=1$. Replace it
and the large classes by stars and delete $S$. The remaining
four classes must cover ordinary demand on thirteen up to the
listed errors. Use the [cycle bound](cycle-cover.md#theorem) with
$h=a+g$ individual errors and $q$ four-sets. When using a trace
put $h=a+b$ instead. The following also suffice for a contradiction.

| Trace | Sufficient condition |
|---|---|
| Pair | $8h+21q<126$ |
| Triple | $h+3q\le20$ |

Indeed fix the free point off the trace and pair the other twelve
uniformly subject to hitting the trace. For a pair the largest
probabilities of retaining three, four or five specified paired
points are $8/9,2/3,8/21$. For a triple they are $22/27,4/7,8/27$.
Prescribe a uniform edge inside the trace. If it meets a given
set once, use the unconditional retention probability on the
remaining ten for one fewer point. If it misses, use that for
the same number of points. An internal edge gives zero. Taking
the maximum over intersection sizes gives the stated values.

Thus the expected completion costs per site and per four-set
are at most $16/21,2$ in the first case and $16/27,12/7$ in
the second, including prescriptions using the free point. The
total expectation is below twelve. Complete the matching of
cost at most eleven to a cycle.

## Counting on further restrictions

For a set $I$ of one through four more points let
$m=13-|I|$, $z=j-4-\sum_{y\in I}d_y$, $E=a+(m-4)q$.
Replacing the large classes by stars requires the small classes
to supply at least
$$
              \binom m5+z\binom{m-1}4-E
$$
memberships off $S\cup I$. For $m=12$ also keep the large
classes centered on the twelve. Then use as $E$ the losses from
the large classes centered on the three deleted points only,
**minus** the minimum charges of the large classes retained,
using [the twelve-point row](surplus-fifteen.md#charging-a-deleted-set).
Maximize the deleted allowance over all possible portions at the
third point.

The capacities for one small class are $293,210,126,126$ for
$m=12,11,10,9$ by projection, Erdős–Ko–Rado, complementary pairs
and the total count. When its center belongs to $I$, reduce the
capacity to at most $g$, or even $\binom{m-3}2+b$ with a triple.
For a triangle losing one vertex allow $\binom{m-2}3+b$, and
losing two or more allow just $b$. On eleven points the sum of
the smallest $j-z-2$ capacities plus $E$ must reach 85. Dropping
these classes would leave just $z+2$ colors for mass $z$, so
use [the eleven-point loss theorem](losses-eleven.md#theorem).

## Enumeration

Run `leancap-run python3 -B two_surpluses.py` after
`leancap-run bash replay-mixed-lists.sh` and the tests in
[the four-class replay](four-small.md#replay). Use the original
[distribution generator](low_fifteen.py) with two surplus
points, $j\ge5$ and at most one double. The numbers of distributions
before the comparisons are 468 with units alone and 232 with
one double.

First track points of positive $d_y$ and the double, then repeat
tracking all marked points outside $S$. Call this set $H$. For
each small-class description determine the eligible single
centers by the tests above. A triangle needs three distinct
eligible centers, any other controlled class needs one. If $u$
of these are still needed after counting all eligible centers
outside $H$, try all choices of $u$ in $H$, using zero when
the outside already suffices. This can only relax the tests,
since forgetting any further centers weakens both the collision
and restriction bounds. Only take $I\subseteq H$.

Try multisets of the resulting descriptions and recorded centers
in order of nondecreasing charge. Check each new collision, and
subtract each reduction from full capacity from the corresponding
remaining margin. For the eleven-point test even a partial list
of choices must obey the bound as soon as $j-z-2$ classes have
been chosen. A choice with no recorded center can fill all
remaining positions if affordable. It causes no collision or
capacity reduction, and adds 210 per class on eleven. Otherwise
only strictly cheaper choices need be tried.

| First exclusion | Units | With double |
|---|---:|---:|
| Negative budget | 49125 | 36519 |
| Thirteen | 56086 | 18934 |
| Fifteen | 663 | 1318 |
| Fourteen | 4 | 0 |
| All marked centers tracked, thirteen | 2 | 0 |
| All marked centers tracked, fifteen | 170 | 7 |
| Remaining | 744 | 26 |
