# At least seven small classes at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A [minimum-mass first failure](heavy.md#theorem) on fifteen points
has **seven through nine small classes**, of size at most 726.
There are only [unit marks](unit-fifteen.md#result) and
[one surplus point](filled-units.md#result) $U$. Assign each
maximal large class to a maximum-degree point. Thus there are
**at least two unassigned marks**.

Let $W$ count the marks. Of the $6+W$ classes let $j$ be small.
The [remaining distributions](low-fifteen.md#result) with one
surplus and an [unpaid unit](paid-fifteen.md#result) have
$6\le j\le9$ and $5\le W\le10$. The marks without an assignment
form a set $D$ of size $j-5$. We exclude $j=6$, so $D=\{x\}$.
Call every point outside $D$ full, including $U$.

Run `leancap-run python3 -B six_units.py` after the
[cycle and matching checks](unit-fifteen.md#replaying-the-reduction).
The code keeps the large class at each full mark other than
$U$ separate. This makes the same prices apply to every
choice of small classes.

## Charges and descriptions

Use the [three charges and two loss allowances](two-surpluses.md#charges-before-choosing-a-center).
At $U$ add the allowances for its $1+e_U$ classes, obtaining $L$.
At each full mark in the other fourteen use a single row $G_i$.
At support five the [four-set exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark)
requires the last four rows at all marked centers. Use the
[Hilton–Milner bounds](filled-units.md#the-two-ways-to-choose-centers)
on **distinct** marked centers, with at most eight at support
ten by [six-point blocks](few-units.md#six-point-blocks-of-unit-centers).
At support six with a marked Hilton–Milner center discard
choices with two other full marks outside $U$ using the rows
180 or 200 by [moving the center](moving-hm.md#theorem).
It is enough to test this just among the $G_i$.

Require nonnegative slack in the [two budgets](six-double.md#enumerating-the-choices).
On fifteen subtract the large charges and $275j$ from 3003.
On fourteen off $U$ use the surviving large charges with the
stated Hilton–Milner correction, the losses at $U$ and $163j$.
For each possible center $y\ne U$ take the room $B_y$ on
thirteen in that proof, using its actual row if any.
Let $a,q$ denote the two loss columns of any total, counting
individual sites and four-sets.

Use the same small-class descriptions as in that argument.
Every described class offers a fixed center and a triple with
one or two outliers, or the three vertices of a triangle with
the opposite pair and no outliers. The following costs are
above the minimum small charges.

| Ground | Triangle or triple with one outlier | Triple with two outliers | Undescribed |
|---|---:|---:|---:|
| 15 | 0 | 30 | 55 |
| 14 | 0 | 18 | 36 |

The center choices on fourteen are made afresh. Each offered
vertex of a triangle costs 245 of its room, each fixed center
365, on either ground.

## The deletion test for full choices

Take two described classes offering only full points. Delete
$U$ and one offered center each, padding by ordinary points
without assignments to reach three deletions. Delete the two
classes and all large classes centered at deleted points. This
leaves three colors above the remaining weight. We must have
[ten losses on every matching](ten-losses.md#theorem).

Use the [two-class tests](six-double.md#pricing-the-exceptions).
Sum the losses at the deleted centers only, adding outliers
to $a$.

* Try $a+6q\le17$ or the [mixed matching table](mixed-lists.md#theorem)
  with the two traces. With at most one triangle any choice
  passing a test suffices.
* With two triangles the centers can be chosen to hit two
  designated four-sets at $U$ as well as their surviving
  traces. Require for every choice either the first inequality
  or $a+4(q-\min(2,q_U))\le9$, where $q_U$ counts four-sets
  at $U$.

Here is an additional restriction. **The two classes cannot
share any full mark among their choices. Also at most one
class can offer an ordinary point or $U$.** For a shared full
mark other than $U$ the checker has $B_y<610=365+245$, so
only a pair of triangles needs attention there.

If two triangles meet, choose a common vertex for one and a
different vertex of the other. At most one opposite pair
survives. Even four large lists suffice for a contradiction.
For $q=0,1,2,3,4$ their site counts are at most $16,13,10,7,4$
respectively, all within the one-pair row of the mixed table.
For disjoint triangles with an ordinary or $U$ option each,
choose these options. The only large losses are from $U$ and
$a+6q\le14$. With at most one triangle and these options for
both classes, the mixed table absorbs the losses at $U$ and
all outliers.

Thus in `fits` represent an ordinary option or $U$ by one
free position. No position can occur in two chosen descriptions.
For a triangle retain every offered full mark outside $U$ and
include the free position once if it has any other choice.
Try all sets of descriptions compatible in pairs and within
the budget and room limits. The search uses nondecreasing cost
and accepts a partial choice if every remaining class can be
undescribed. It is a necessary test for the indicated number
of small classes to have no described choice in $D$.

## If a class can use the unassigned mark

First work on fifteen. Suppose a described class offers $x$.
Replace it and all large classes by stars and delete $U$.
The remaining five classes must cover ordinary demand on
fourteen up to their exceptions. Try the [cycle test](six-double.md#no-choice-at-the-deficit-point)
on the original large list splits and one medium trace with
its outliers, counting Hilton–Milner exceptions singly. A
successful cycle contradicts Schrijver's theorem.

The checker `assignments` makes 15,816 comparisons of large
lists. At five marks it keeps the lists at $U$ separate. In
every case the test succeeds with a triple and one outlier.
It always works except for these two disjoint sets of cases,
both at five marks.

* In 17 comparisons a triangle may escape. The remaining
  slack is 33, and the triple test works even with two
  outliers.
* In 103 comparisons a triple with two outliers may escape.
  The triangle test works.

For these comparisons use the indicated large lengths and
common traces to recover the coarser charges on thirteen
and the deletion allowances. Lengths two through four use
individual sites unless a four-set is used for a common
four-set of length at least three. Longer lists without a
common four-set use one four-set and one site. These are
the same table rows as before. In particular the length
replacements within the common-four-set and long-triple
groups preserve these allowances.

Try every positive number $i$ of classes offering $x$, paying
245 of $B_x$ per triangle or 365 per triple. The latter also
consume 30 each of the original slack. Use the deletion test
for the other $6-i$ classes with the remaining budget. All
231 tests fail. Hence no described class on fifteen offers $x$.

## Two cheapest on the restriction

The charge comparison now tries 5914 budgets. The deletion
test for all six classes on fifteen leaves 31 of them. For
each, let $a,q$ count losses from **all** large classes. We
have
$$
             16a+48q<264,\qquad 40(a+2)+128q<792.
$$
Thus a described class on fourteen offering $x$ would contradict
the [seven-pair cycle test](paired-fourteen.md#theorem) with the
assigned pair or triple and outliers. Run the deletion test on
fourteen. The only remaining comparison has five marks with
$U$ marked and five large classes each giving two individual
sites. The extra budgets are 278 on fifteen and 230 on fourteen.

Take the two cheapest restricted classes on fourteen. Their
charges are at most $163+\lfloor230/5\rfloor=209$. Use
[the alternatives through charge 212](fourteen.md#two-more-trace-bounds).
Each gives a pair or triple with at most two outliers, so
neither can offer $x$ by the seven-pair test with at most
twelve sites. Delete them at full points as before. At most
eight large sites are charged.

If a triple is available, use the two-trace table with at
most twelve sites. If one class offers the three vertices of
a triangle up to one outlier, choose centers making the two
opposite pairs disjoint or killing one. Against a fixed pair
use a point of intersection if possible. Two prescribed edges
and at most twelve sites fit the uniform completion bound.

Otherwise each class has at most eleven exceptions or has
at most eighteen with a common pair. With two short lists
use $8+22\le41$ individual sites. With a common pair for one
of the longer lists prescribe it and use $8+18=26$ sites.
Both contradict the mixed matching table. This excludes
six small classes.
