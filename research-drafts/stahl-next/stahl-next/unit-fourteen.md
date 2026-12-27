# Only unit marks at fourteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

For the last residue at rank five the sufficient test at fourteen
points is now
$$
                     \chi_6(KG(14,5))=20 .
$$
In a [minimum-mass first failure](five.md#normalization-and-capacities)
there would be five, six, seven or eight marks, **all of weight
one**. Completing them to all ones gives the test. This follows
by excluding the double mark from the
[seven weight profiles](few-units.md#result).

Take maximal classes and assign the large ones, of size above
550, to points of maximum degree. By [absence of a surplus](no-surplus.md#theorem)
each point receives at most its weight. Call it full if it
receives exactly its weight, so ordinary points are full. There
are $j\in\{6,7,8\}$ other classes and $j-5$ unassigned units.

Call a class of size 517 through 550 medium. Use the
[common triple theorem](wide-fourteen.md#theorem) to assign
medium classes as follows.

* For a triangle allow any of its three points. All exceptions
  contain the opposite pair.
* Otherwise fix one center. A triple covers all but at most two
  exceptions.

## Two medium classes at full points

For a saving, deleting two points $x,y$ and $e_x+e_y+2$ classes
must leave at least six lost incidences on **every** matching of
the remaining twelve points by [the matching theorem](six-losses.md#theorem).
Use the large classes assigned at the deleted points first.
They have [admissible lists](six-centers.md#a-matching-lemma).
For a medium class deleted with its center we need charge only
its exceptions.

**Two medium classes other than triangles cannot both be centered
at full points of weight at most one. Nor can both be centered at
a full double mark.** Delete the two centers. If equal use any
further ordinary point. There are at most two large lists.
Prescribe edges in the two triples, allowing four extra sites.
For each large list take four sites or a quadruple with one extra
site. For zero, one or two quadruples this gives at most $12,9,6$
extra sites, within the [mixed bounds](no-surplus.md#mixed-prescriptions-on-twelve-points)
$13,9,7$ respectively.

**Two triangles cannot both have all their choices full.**
If they meet, choose a common center in the first and a different
center in the second. The second has no surviving exception.
One prescribed edge and at most three large lists suffice by
[the six-list bound](six-centers.md#a-matching-lemma). This works
whenever the common point and the second choice are full.
If disjoint choose two full centers of weight at most one.
Prescribe the two disjoint opposite pairs.

For clarity, with two disjoint prescribed edges **any two
admissible lists** can be reduced to five retained entries.
Two short lists give expected count at most $8\cdot4/7<6$
by [uniform completion](fourteen-centers.md#four-large-classes-on-one-matching).
With at least one long list hit its quadruple as well. A quadruple
not already hit has at least two free points. A second short list
leaves at most five entries with the first extra site.
For a second long list there are at most four retained extensions
of its quadruple in any matching. Hit one of the at most two
extra sites if needed. After at most three prescribed edges any
unhit five-set has at least two free points. This proves the claim.

## Paying all unassigned units

Suppose there is one double and $i=4,5,6$ unit marks. Run
`python3 -B unit_fourteen.py`. The following are all the remaining
center counts grouped by $i,j$ and the **original weights** of
points carrying the unassigned units, listed once per unit.

| $i$ | $j$ | Weights | Rows | Cycle tests |
|---:|---:|---:|---:|---:|
| 4 | 6 | 1 | 1 | 68 |
| 4 | 6 | 2 | 1 | 570 |
| 4 | 7 | 2,2 | 1 | 3 |
| 5 | 6 | 1 | 2 | 164 |
| 5 | 6 | 2 | 4 | 856 |
| 5 | 7 | 1,2 | 1 | 12 |
| 5 | 7 | 2,2 | 3 | 42 |
| 6 | 6 | 2 | 2 | 28 |
| 6 | 7 | 2,2 | 1 | 3 |

**Distinct medium classes cannot be assigned to pay all the
unassigned units.** Otherwise replace those and all large classes
by stars. Five colors must pay ordinary demand except at the
lost sites. Try every combination of the [large-class types](link.md#keeping-the-number-of-exceptions-in-the-price-table)
within the total budget, using 165 for each of the $j$ smaller
classes. As in the [earlier cycle proof](paired-cycles.md#leaving-only-ordinary-demand)
use the common traces, individual sites or the two options for
three-leaf classes. Try every count of triangles among the $j-5$
new assignments, taking one pair per triangle and a triple and two
sites for every other new assignment.

The $u$ Hilton–Milner exceptions are all on the same six marks
when present. Indeed there are six marks or seven with at least
three distinct unit centers of these classes. In the latter case
the [six-point block argument](few-units.md#six-point-blocks-of-unit-centers)
applies unchanged. Each block contains at least $u-1$ of the
centers, so only one block occurs. Thus one pair can cover any
four of these sites by avoiding the corresponding omitted points.
Two disjoint pairs inside the six marks cover all. Allow these
options in addition to individual sites.

The [linear forest schedule](five.md#a-general-cycle-lemma)
succeeds in every comparison. For the two-pair option one can
also choose both prescribed edges in advance since they are
disjoint. The stable sites require six colors, a contradiction.

## Forcing an assignment

The slack above the minimum charges of the large classes and
$165j$ bounds the number of classes below size 517 by the slack
divided by 34, rounded down. The following counts use this
bound in [the checker](unit_fourteen.py).

For $j=6$ there are at least three medium classes, at least four
if the double mark is full. All choices have to be full by the
cycle argument. At most one class is a triangle, at most one other
class has center of weight at most one, and at most one has
center at a full double. This contradicts the counts.

For $j=7$ and two units unassigned at the double there are at
least five medium classes. At most one can have the double mark
among its choices. Among the rest at least two are triangles or
at least two are not, contradicting the full-point bounds.

For the row with unassigned units at different marks the slack
is at most 19. All seven classes are medium. If both marks are
available, only one class can have either available, since two
distinct assignments were excluded. Six classes would have only
full choices, impossible again.

Thus one of the two marks is unavailable. Write $b$ for the other.
All full points have weight at most one. There are at most two
triangles. Indeed two disjoint triangles or two sharing a full
point give the previous contradictions since each has at least
two full choices. So any three would have to meet pairwise just
at $b$. Delete $b$ and a full point of the third triangle.
Delete the three triangles and the at most two large classes
assigned at the two deleted points. The third triangle leaves no
losses and the other two have disjoint opposite pairs, a case
already proved.

There are now at least five other medium classes and at most
one centered at a full point. Choose three centered at $b$.
Delete $b$ and any ordinary point, those three classes and the
large class at $b$ if present. This last class then has a double
center and at most three exceptions by the 19 units of slack.
The three medium charges are individually at most 184, so use
four sites or a triple with one extra site for each. With
zero to three triples the total numbers of extra sites are
at most $15,12,9,6$. The mixed bounds $24,20,13,7$ suffice.
This finishes the exclusion.
