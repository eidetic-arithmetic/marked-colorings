# Four or more opposite prescriptions at small residual weight

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Take a minimum-mass first failure on 17 through 25 points. At a
deficient four-set without a five-extension choice, suppose at
least four opposite cores have size at least two. By
[four extensions](Upper-25-Deficient.md#theorem) at least one
has size four. Use the [singleton deletion](Upper-25-Deficient.md#keeping-the-incidence-condition-under-deletion)
on the complement, keeping every prescription, with remaining
order $l$ and weight $a$. Then **$l\ge13$ and $a\ge2$**.

## Stopping at twelve

There are $7+a$ names, with each point occurring in at least
$1+e_y$ prescriptions, including the remaining singleton labels.
Vanished names may keep their labels. The
[cover number of six](Lower-Deficient.md#a-covering-condition-on-the-cores)
applies, since each class helps only on sites containing its
prescription.

We first check the needed form of the four-list bound. One
cannot choose four nonsingleton prescriptions including a four-set
such that the selected pairs are mutually disjoint. Indeed a
matching hitting the selected pairs and triples leaves at most four
entries per remaining four-set. With two four-sets, any two pairs
or triples admit equal or disjoint edges. For more than two
four-sets use the [mixed table](mixed-lists.md#theorem), treating
the four-sets as quadruple lists. In all cases with at least two
four-sets this contradicts [ten losses](ten-losses.md#theorem).

With exactly one four-set, three triples always admit a matching.
Use any shared pair first or apply Hall with two representatives
per triple. If a pair occurs and the three smaller prescriptions
cannot all be hit, [the same Hall argument](Lower-Four-Lists.md#finishing-the-matching)
gives union size at most five. Hence at least three points lie
outside all four prescriptions. Any two such points must occur
together in a retained prescription. Otherwise delete those points
and drop $2+e_i+e_j$ other labels incident there, possible by
the incidence condition. The [complementary pairs count](Lower-Four-Lists.md#a-retained-class-covering-the-unused-points)
on ten points gives a contradiction. That proof's shortfall
bound $596<3\cdot210$ also gives at most two retained prescriptions
of size at least two. Thus one contains all the outside points.
Exchange a pair list for this label with a prescribed pair of
outside points. Hit the other two smaller prescriptions by equal
or disjoint edges, disjoint from this new pair. Again at most
four entries remain.

Consequently there are one or two prescriptions larger than
pairs. In the first case the pairs have matching number at most
two. In the second they meet pairwise. Now use the
[split and merge proof](Lower-Options.md#four-or-more-larger-cores).
Its two tests use only the incidence condition, the first by
subtracting the singleton counts, the second by summing the
eleven cyclic demands. Its pair-count bound uses Erdős–Ko–Rado
on the twelve points, and merging needs only that each member
contains its prescription. These statements all hold for the
retained labels even if some restrictions have vanished. This
excludes both cases.

## Above twelve

Use the [numerical profiles and cycle tests](Upper-25-Quartic-Budget.md#orders-and-weights-after-the-deletion)
up to and including the test after paying incident cores.
The surviving lists $T$ at $a\le1$ are as follows. All have $a=1$.

| $l$ | $T$ |
|---:|---|
| 13 | 22244, 2444, 3344, 3444, 4444 |
| 14 | 3444, 4444 |
| 15 | 4444 |

To reproduce the table run the following under the same Python
environment as [the budget check](upper25_quartic_budget.py).

```python
from upper25_quartic_budget import candidates, paid_cycle
for l, a, z, T, B in sorted(set(candidates())):
    if a <= 1 and not paid_cycle(l, a, T):
        print(l, a, T)
```

For $22244$ the incidence count is exact. The four remaining
rows after paying one of the two incident at $v$ are disjoint.
A cycle with an internal edge of each row leaves only four names
on the stable sites at thirteen, impossible by Schrijver.

For four rows, keep just one occurrence per ordinary point and
two at $v$. Every row retains at least two points, since there
are at least fourteen occurrences left and the other three
rows have size at most four each. Shrinking the rows only
increases the sites their names may serve. Thus $l-8$ further
names must meet demand one plus the indicator of $v$, decreased
by the number of rows contained.

At thirteen pair the ordinary points with one internal edge in
each row having at least two ordinary points. There can be only
one exceptional row with a single ordinary point $u$, since the
total size is fourteen. On sites respecting this matching we
need at least [six further names](Upper-25-Square.md#a-matching-with-a-marked-pair),
a contradiction. At fourteen and fifteen the two smallest
rows have total size at least seven and cannot both fit in one
site. At fifteen all four rows have size four. At fourteen
exactly one has size three. The
[one-column theorem](Upper-25-One-Column.md#theorem) applies,
whether or not the triple contains $v$. It requires at least
$l-7$ further names, the final contradiction.
