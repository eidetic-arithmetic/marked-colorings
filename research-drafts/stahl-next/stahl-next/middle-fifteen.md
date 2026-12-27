# Choosing the fourth class before the last deletion

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

At fifteen points in a [minimum-mass first failure](heavy.md#theorem)
with a triple mark, **at least five classes have size at most
726**. This excludes 41 of the [68 center distributions](surplus-fifteen.md#result).
We use both surplus points to bound a size on fourteen, then
pass straight to twelve. Working only on the common thirteen
can leave every class below the size needed to control its
exceptions.

## Three ways of making a matching

Consider four intersecting classes on thirteen points. Away from
$a$ individual sites and extensions of $q$ specified four-sets
they cover every five-set. We also allow one class to come with
information from a larger ground. We call the members of this
class off a chosen center its exceptions. To remove the class,
delete its center, or delete any point if the center is already
absent. Only exceptions can be lost. A trace lost in the deletion
has no surviving extensions.

On the twelve remaining points apply [the square bound](square-cover.md#theorem)
to the three other classes. Each retained site costs one, each
retained four-set two. Suppose all but at most $b$ of the extra
exceptions contain a fixed pair or triple. Prescribe an edge
of this trace uniformly before completing the matching. The
[conditional frequencies](ten-losses.md#ignoring-a-pair-or-triple)
give contradictions in the following ranges.

| Exception information | Sufficient for a contradiction |
|---|---|
| At most $b$ sites | $a+b+4q\le41$ |
| Pair with at most $b$ outliers | $2(a+b)+7q\le52$ |
| Triple with at most $b$ outliers | $7(a+b)+27q\le236$ |

**If the class lies in a triangle apart from $b$ outliers**,
it suffices that
$$
                   16(a+b)+56q<630 .
$$
Indeed if all three vertices are present delete a uniformly
chosen vertex of the triangle and prescribe its opposite edge.
The original $a$ sites, four-sets and outliers are all fixed
before this choice. A site meeting the triangle in one point
has probability at most $(2/3)(8/21)=16/63$ of surviving.
A four-set has probability at most $(2/3)(2/3)=4/9$. When the
intersection is empty use $8/63$ and $8/21$, and with at least
two points nothing survives. Thus the expected cost is strictly
below ten. If a triangle vertex was already absent one can delete
another and leave only outliers, using the first row instead.

## The two deletions at fifteen

Use the [charges and distributions](surplus-fifteen.md#original-charges)
at maximum weight three. Write $j$ for the number of small classes.
For $j=4$ there are two surplus points. Each has one large assignment
more than its weight, and all other points have exactly their
weight since the signed counts sum to two. Replacing all large
classes by stars and deleting both surplus points leaves ordinary
demand on thirteen, up to the exceptions of all large classes.

The following table refines the allowances of the earlier count.
At fourteen we charge a class when its chosen center survives.
The last two columns count possible losses when it is replaced
by a star, on any subset of the points. Take the first row for
a Hilton–Milner class. A strict center cannot use a common
four-set when it has several exceptions.

| Original exceptions | Charge at 15 | Charge at 14 | Sites | Four-sets |
|---|---:|---:|---:|---:|
| One | 125 | 69 | 1 | 0 |
| Two with common four-set | 180 | 103 | 2 | 0 |
| At least three with common four-set | 200 | 117 | 0 | 1 |
| Two others | 215 | 123 | 2 | 0 |
| Three others | 235 | 137 | 3 | 0 |
| Four others | 255 | 151 | 4 | 0 |
| At least five others | 255 | 151 | 1 | 1 |

Use [the size table](link.md#keeping-the-number-of-exceptions-in-the-price-table)
and [the common four-set up to one outlier](projection.md#longer-lists).
If all exceptions survive at fourteen, the same size table
applies whenever the restricted class is above triangle size,
since the center [still has maximum degree](fifteen-weights.md#charges-after-deletion).
Otherwise the charge is at least 165. A lost exception forbids
126 sets through the center. At most nine extensions of a common
four-set survive off the center on thirteen points. Without a
common four-set at least 35 more sets are forbidden and at most
ten exceptions survive. This justifies both columns.

For **each** surplus point separately delete it and its large
classes. Use the [budget at fourteen](surplus-fifteen.md#charging-a-deleted-set)
over the minimum charge of 163 per small class. Improve the
remaining large-class charges by the table and count only the
listed sites plus ten per four-set from the removed classes,
since each four-set has ten extensions on fourteen points.
Keep the smaller slack $B$. If nonnegative, one of the four
small classes on the corresponding fourteen points has charge
at most $163+\lfloor B/4\rfloor$. Use this class in the argument
on thirteen, even if its center is the second surplus point.

## Numerical comparisons

Run `leancap-run python3 -B middle_fifteen.py`. For each of
the 41 rows, [the checker](middle_fifteen.py) takes multisets
from the table separately at the two surplus points and jointly
at all other points. It respects the original total charge
bound of 3003, with 275 per small class. For the remaining rows
after 5461 negative slacks, here are the separate maxima.

| $q$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $a$ | 25 | 22 | 20 | 17 | 14 | 11 | 8 | 5 |
| Charge of cheapest class | 199 | 196 | 198 | 194 | 196 | 192 | 189 | 182 |

Apply [the fourteen-point size theorem](wide-fourteen.md#theorem).
The triangle case with even one outlier always passes the triangle
comparison. In 3898 cases the charge is at most 198 and the
triple test with two outliers works. For one other case the
charge is at most 194, so use a triple with one outlier or at
most five sites. The final case has charge at most 212 and
passes the pair test with two outliers. This also handles a
triple with two outliers by choosing a pair inside it. No
assignment with four small classes survives.
