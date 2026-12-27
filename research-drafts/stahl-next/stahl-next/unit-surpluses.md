# Two surplus points force exactly five unit marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) at fifteen
points with two surplus points, **there are exactly five unit
marks and all other weights vanish**. Every class of size above
726 is centered at a mark and has at least two exceptions.
The remaining distributions in order of increasing number $j$
of small classes are

| $j$ | Large classes at the five marks |
|---:|:---|
| 5 | 22110 |
| 6 | 22100 |
| 7 | 22000 |

Run `leancap-run python3 -B size_375.py` and
`leancap-run python3 -B unit_surpluses.py` after
[the two-surplus replay](two-surpluses.md#enumeration) and
[the strict-list tests](strict-lists.md#the-two-distributions).

## A single unpaid point

The [two-surplus bound](two-surpluses.md#result) and
[exclusion of a surplus double](strict-lists.md#theorem) leave
just three other distributions. In each, delete the two surplus
points $S$. The four large classes there each have all
exceptions through one four-set. All but one point $x$ on
the remaining thirteen have as many large classes centered
there as their weight. Call these other points full. At $x$
the shortfall is $j-4$. The following numbers are read from
the surviving comparisons by [unit_surpluses.py](unit_surpluses.py).

Here $p$ bounds the sum over the $j$ small classes of the
charges $495-|F'|$ of their thirteen-point restrictions $F'$
**above 85 each**. Write $(a,q)$ for the allowances of individual
sites and four-sets from all large classes including those on $S$.

| Distribution | $x$ | $j$ | $p$ | $(a,q)$ |
|---|---|---:|---:|---|
| One double with one assignment, units 2211 | Double | 5 | 117 | $(8,4),(5,5),(2,6)$ |
| One double with no assignment, units 2211 | Double | 6 | 113 | $(4,4)$ |
| Units 221110 | Unit | 5 | 127 | $(2,6)$ |
| Units 221110 | Unit | 5 | 145 | $(6,4)$ |

## All large restrictions must use the unpaid point

Any $F'$ of size at least 375 must use $x$ as its maximum-degree
point. Indeed if a full point $y$ has maximum degree, delete $S,y$,
their centered large classes and this one small class. There are
three colors above the remaining mass. Besides the four four-sets
from $S$, the large class at $y$, if present, costs two sites or
one more four-set. Apply [the size-375 theorem](size-375.md#theorem).

* With thirteen or fewer exceptions use the
  [mixed matching table](mixed-lists.md#theorem) at four
  four-sets and at most fifteen sites, or five and thirteen.
* With a pair and two outliers prescribe the pair. Four four-sets
  and at most four sites, or five and two, fit the same table.
* With two four-sets use the [six-list bound](six-centers.md#a-matching-lemma)
  on the large lists and one of the four-sets, counting the
  other at four on the matching.

Each test contradicts [ten losses](ten-losses.md#theorem). The
argument also excludes any triangle with at most one outlier
at charges through 117, since it could use a full vertex with
the opposite pair. For later use, this last exclusion applies
even if that vertex does not maximize the degree.

Call a restriction of charge at least 121 unrestricted. The
other restrictions have at most 120 members off $x$. Here
are the bounds on the twelve points off $S,x$, using
[projection](projection.md#theorem) and the
[earlier size table](wide-thirteen.md#theorem) for the smaller
charges.

| Charge | Extra cost at least | Members at most |
|---|---:|---:|
| 85–89 | 0 | 3 |
| 90–105 | 5 | 36 |
| 106–117 | 21 | 37 |
| 118–120 | 33 | 120 |
| At least 121 | 36 | 293 |

For $p=127$ omit the first row. Otherwise replace such a class
at $x$ and all large classes by stars. On thirteen points off
$S$ every remaining mark is paid and the other four classes face
ordinary demand up to $2+3$ sites and six four-sets. The
[cycle theorem](cycle-cover.md#theorem) contradicts this.
For $p=145$ omit the first two rows. Through charge 105 a
class costs at most five sites or a triple and one outlier.
Together with six sites and four four-sets use the same theorem
or the [cycle through a triple](two-surpluses.md#when-centers-coincide)
since $6+1+3\cdot4\le20$.

## Three unrestricted classes

Keep all large classes centered on the twelve. Their charges
must be paid on top of ordinary demand. Thus the small classes
must supply at least 792 plus these charges, less 32 from the
four four-sets at $S$ and the allowances at $x$. There are at
least two large classes retained at charge at least 23 each,
and the list at $x$ costs at most nine. This requires at least
797 memberships.

Try multisets of $j$ rows from the table, charging at most $p$
in extra costs. With at most two unrestricted classes the largest
total capacities at $p=117,113,127,145$ respectively are
$778,748,778,697$. We need exactly three unrestricted classes,
and this is already impossible at $p=145$ since $108+42>145$
and even four unrestricted classes leave too little for the fifth.

Delete the $j-3$ other small classes with $S,x$ and the large
classes centered there. The number of colors is again three
above the remaining mass. Use the four four-sets at $S$ and
the following allowances.

* At $p=117$ two more classes have at most nine extra cost
  together. One has charge below 90, the other at most 94.
  Thus we have three sites from the first, and three sites or
  a triple with one outlier from the second. Add at most four
  sites or a four-set with one outlier from the large class at $x$.
* At $p=113$ three classes have at most five extra cost together.
  Two supply at most six sites, the third at most three sites or
  a triple with one outlier. There is no large class at $x$.
* At $p=127$ the two other classes start at charge 90 and each
  has charge at most 99. Each contributes at most four sites or
  a triple with one outlier. There is no large class at $x$.

In each case the [mixed matching table](mixed-lists.md#theorem)
allows at most nine retained entries. In particular the case
with two triples uses only two additional sites with four
four-sets. This final contradiction proves the result.
