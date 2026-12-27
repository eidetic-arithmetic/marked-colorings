# Two surplus units at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

At order fifteen take a [minimum-mass first failure](heavy.md#theorem)
with maximum mark three. There is **one triple mark, four through
seven unit marks and no other marks**. Assign the large classes to
maximum-degree points. At most two points have more assignments
than their weight, and each such point has just one extra.

Write $s$ for the number of these points and $j$ for the number
of small classes. Here are the remaining counts of distributions
up to permutations. The checker records the number of
Hilton–Milner classes at each point separately.

| $s$ | $j=4$ | $j=5$ | $j=6$ | $j=7$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 2 | 1 |
| 1 | 0 | 13 | 4 | 0 |
| 2 | 41 | 5 | 2 | 0 |

Run `leancap-run python3 -B surplus_fifteen.py`. This calculation
uses the [square-cover bound](square-cover.md#theorem) for ordinary
demand and the [mixed matching bounds](#three-deletions) with marks.
It uses no estimates for the size of the link at the triple mark.

## Original charges

By the [preceding reduction](fifteen-weights.md#result), the mass
$W$ is at most sixteen and the support size $z$ at least five.
There are $6+W$ maximal intersecting nonstar classes. Use the
same large classes of size above 726 and small classes of size
at most 726. The sum of $1001-|F|$ is at most 3003.

At a point $v$ of weight $e_v$, record three counts of large
classes. The [repair tests](repair.md#one-exception) and the
[size table](link.md#keeping-the-number-of-exceptions-in-the-price-table)
give the following rules.

* Hilton–Milner classes cost 125. Allow them only when at least
  six points, including $v$, have weight at least $e_v$.
* If fewer than three points have weight at least $e_v$,
  all other classes there are called strict. Their exceptions
  cannot have a common quadruple. Indeed two surviving extensions
  require two other points of at least this weight. With just one,
  all four leaves would also have to reach this weight. Strict
  classes cost at least 215.
* The remaining large classes cost at least 180. Each small
  class costs at least 275.

There are at most sixteen large classes outside Hilton–Milner.
Replacing all large classes by stars costs at most
$7\cdot16+(22-16)<126$ losses on any ten points. Thus
$j\ge2$ by the [sorted-center argument](large-thirteen.md#at-least-five-classes-of-size-at-most-405).
In detail the signed center counts minus weights sum to $6-j$.
On the ten lowest points an intact complementary pair requires
a sum at least $2-j$. The eleventh entry is therefore nonpositive.
For $j=2$ require at least 70 possible losses on eleven points,
allowing one per Hilton–Milner class and eight per other large
class.

## Charging a deleted set

For a point with $c_v$ large classes let its surplus be
$(c_v-e_v)_+$. For now let $s$ be the sum of surpluses.
By the [three-center bound](fifteen-weights.md#three-centers)
the points of weights zero and one contribute at most two in
total. Any three positive surpluses have combined **weight** at
least four, since six admissible lists fit one matching.

Delete a set $I$ of $r$ positive surplus points and all classes
centered there. Allow padding with ordinary points having no
classes. Put $m=15-r$ and $t=\sum_{v\in I}(c_v-e_v)$.
With $A_m=\binom{m-1}4$ the available charge for the remaining
classes is at most
$$
           (m-9+r-t)A_m-\binom m5+E_I .
$$
Indeed the remaining palette has $m-9+r-t$ names above the
remaining mass, and $E_I$ bounds all surviving exceptions of
the deleted classes. Use one per Hilton–Milner class and $m-3$
per other class by [admissibility](projection.md#longer-lists).
The lower charges on the remaining classes are as follows.

| $m$ | Hilton–Milner | Other large | Strict | Small |
|---:|---:|---:|---:|---:|
| 14 | 69 | 103 | 123 | 163 |
| 13 | 34 | 53 | 63 | 85 |
| 12 | 14 | 23 | 27 | 37 |

For the first two rows use [charges after deletion](fifteen-weights.md#charges-after-deletion)
and for the last column use [projection](projection.md#theorem).
At twelve each large list at a surviving center has at most eight
surviving exceptions. A lost exception forbids at least 35
four-sets in the link, giving charge at least 27. Otherwise for
one or two exceptions count the forbidden sets directly. Two
without a common quadruple forbid at least $2\cdot15-1=29$.
For three through eight the
[four-shadow](twelve.md#how-many-exceptions-can-be-afforded) of
the complementary six-sets minus the exception count is at least 28.

**No two points can supply three surplus units.** If $s\ge3$
and some surplus exceeds one, take two positive points reaching
three or pad with an ordinary point. At least three marks remain.
At $t=3$ the budget at thirteen is at most
$693-495+10(6+3)=288$ since the deleted weights sum to at most
six. The remaining palette has at least six names, at least two
small. Their charge is at least $4\cdot34+2\cdot85=306$.
For larger $t$ the budget is already negative. An ordinary padding
point exists when needed because a triple mark and fourteen
other marks exceed the mass bound.

For every remaining distribution try all choices of $I$ for
$r=1,2,3$ and the padded pair for a single surplus of two.
Here is a useful correction. If $a$ marked points were deleted,
a Hilton–Milner exception at any surviving marked center loses at
least $k=6-z+a$ points. When $k>0$ its retained charge is at least
$\binom{m-6+k}4$. At a deleted marked center it loses at least
$k-1$, so count no surviving site there if $k>1$.

Generate multisets of center counts separately at each weight
with the constraints in [original charges](#original-charges)
and the surplus bounds. In [the checker](surplus_fifteen.py)
`initial` gives 1355 rows. The charge comparisons remove 1027
at fourteen, 221 at thirteen and 21 at twelve.

## Three deletions

Of the 86 remaining rows, 18 have $s\ge3$. Try each triple of
positive points, deleting three more large classes than their
combined weight. The remaining palette of size three plus the
remaining mass would require [six lost incidences](six-losses.md#theorem)
on every matching of the remaining twelve points.

Two rows are excluded by [six admissible lists](six-centers.md#a-matching-lemma),
grouping singleton lists by fours. For the rest use these
allowances for large classes other than Hilton–Milner, in the
order charge, individual sites, quadruples.

| Classes | Allowances |
|---|---|
| Strict | $(215,2,0),(235,3,0),(255,4,0),(255,1,1)$ |
| Other | $(180,2,0),(200,0,1),(235,3,0),(255,4,0),(255,1,1)$ |

These follow from the original size table and the common
quadruple with at most one outlier for lists of length at least
five. Spend at most the total available slack over the minimum
charges. With $q=0,1,2,3,4,5$ quadruples allow respectively
$24,22,18,15,11,8$ individual sites including singleton lists.
Use [uniform matching frequencies](no-surplus.md#mixed-prescriptions-on-twelve-points)
for up to three and [the refined pools](six-centers.md#arbitrary-sites-beside-four-or-five-quadruples)
for the last two. This removes thirteen rows.

The last three have $s=j=3$. The signed counts sum to three,
so every weight is paid. Replace **all** large classes by stars
and delete the three surplus points. The three small classes
face ordinary demand on twelve points. Now try the allowances for
all large classes. In every comparison the number of individual
sites plus four times the number of quadruples is at most 41.
This contradicts the [square-cover theorem](square-cover.md#theorem).
The other 68 rows give the table in the result.
