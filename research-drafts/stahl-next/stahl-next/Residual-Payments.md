# Matching on thirteen points and paying down to two marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A second exclusion at fourteen

The [adaptive bound](Upper-25-Adaptive.md#theorem) leaves
$23444$ and $24444$ with total weight three at residual
order fourteen. Both profiles have seven unprescribed names.
Here is another way to [exclude this order](Eighteen.md#proof)
using only matching prices on thirteen and the original
[two-mark lemma](Upper-25-Two-Marks.md#theorem).

Use the [incidence enumeration](Seventeen.md#exhaustion-at-thirteen)
at order fourteen. This allows repetitions up to relabeling.
Try deleting **one unmarked point**, keeping all three units.
On the other thirteen take the
[matching with reserved marks](Seventeen.md#a-matching-with-reserved-marks).
With three unit marks use a free mark and a marked pair.
With a double and a single mark take the two as $x,y$,
forbidding $u$ together with either of them for some ordinary
$u$, and pair the ten other points. If every prescription
contains the deleted point or a forbidden pair, then the
remaining sites need eight unprescribed names by the
[three-column](Upper-25-Three-Columns.md#theorem) or
[two-column](Upper-25-Two-Columns.md#theorem) price.

Run `leancap-run python3 -B residual_payments.py`.
The [checker](residual_payments.py) uses the earlier
[matching recursion](upper25_thirteen.py) with one deletion.
It reserves all marked points and any chosen $u$. On an
unhit prescription choose a new pair from still available
points or delete a still available point of the prescription,
hitting all rows through that point. If no deletion is used,
there are at most thirteen reserved or paired points on success.
Delete a spare point and complete the matching.

| Sizes | Matching | Remaining |
|---|---:|---:|
| 23444 | 203 | 6 |
| 24444 | 496 | 13 |

In all nineteen remaining cases the pair is exactly the double
and single marks. Pay it at the double mark to leave two units
at distinct points. A remaining four-set meets the marks,
so take it as the extra row in the two-mark lemma. At most
two remaining rows are ordinary and they have sizes summing
to at least seven if there are two. Inside any six-set they
would thus meet, so a deletion gives an allowed five-set.
The lemma needs eight names, again impossible.

## Larger orders

Start from the [fifteen profiles](Eighteen.md#the-remaining-fifteen-profiles).
For $t=a+2$ this gives twelve lists with $z=l-7$.
Choose $a-2$ different prescribed names and pay them at
incident units, using each unit at most once. Every site
using a paid name contains its charged point, so the unprescribed
names must supply demand one plus the remaining weight less
the number of surviving rows contained in the site. We seek
a price of $l-6$.

For each incidence pattern try all such payments to four rows.
For distinct marks use [disjoint ordinary parts](Two-Column-Majority.md#theorem)
on four-sets, the [short row lemma](Upper-25-Short-Row.md#theorem)
with a protected pair, and [ordinary deletion](Ordinary-Deletion.md#theorem)
when a separate row of size three or four misses the marks.
For either form of the two units we can use the
[protected rows lemma](Upper-25-Two-Marks.md#theorem).
When a six-set condition is needed, check that every nonempty
collection of ordinary rows with union of size at most six
has a common point. This suffices by deleting the common point.

The same replay checks the following counts. The profile input
comes from the adaptive test, imposing $l\le3a+7$ before the
restriction to $t=a+2$.

| $l$ | $a$ | Sizes | Patterns | Left |
|---:|---:|---|---:|---:|
| 15 | 3 | 24444 | 63 | 0 |
| 15 | 3 | 33444 | 122 | 7 |
| 15 | 3 | 34444 | 601 | 0 |
| 15 | 3 | 44444 | 1261 | 0 |
| 16 | 3 | 34444 | 68 | 0 |
| 16 | 3 | 44444 | 142 | 0 |
| 16 | 4 | 224444 | 1215 | 68 |
| 17 | 4 | 234444 | 2595 | 68 |
| 18 | 4 | 244444 | 619 | 1 |
| 18 | 4 | 334444 | 1548 | 68 |
| 19 | 4 | 344444 | 709 | 0 |
| 19 | 4 | 444444 | 1747 | 0 |

Thus **$l\le18$ at every such deficiency**. Only five profiles
at $t=a+2$ survive, with 212 patterns. In each the short rows
are disjoint from all marks and from all other rows, with
one exception. At fifteen two copies of the very same triple
can consist of all three unit marks. The checker verifies
this as well. The other branch $t=a+1$ has three profiles,
all of weight four at order fifteen or sixteen.
