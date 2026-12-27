# Paying down to two units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [opposite-prescription setting](Upper-25-Adaptive.md#theorem),
the following profiles with $z=l-7$ unprescribed names are
impossible. There are $a+2$ prescribed rows with sizes as
in the table. At most one weight is double and the rest of
the positive weights are single.

| $l$ | Weight $a$ | Sizes |
|---:|---:|---|
| 15 | 3 | 24444, 33444, 34444, 44444 |
| 16 | 3 | 34444, 44444 |
| 17 | 3 | 44444 |
| 18 | 4 | 244444, 334444 |
| 19 | 4 | 344444, 444444 |
| 20 | 4 | 444444 |

Only the pointwise incidence bound is needed. Each point
belongs to at least one plus its weight many rows. The
unprescribed names must pay at least one plus the weight
of a site minus the number of rows it contains, with disjoint
palettes on disjoint sites.

## After payment

Pay $a-2$ units by distinct incident rows. Dropping these
rows and units only weakens the demand. The remaining four
rows have total overlap on the now ordinary points at most
$$
                r=\sum_{D\text{ original row}} |D|-l-a .
$$
Indeed each now ordinary point has lost at least as many
incidences as its original weight. Here overlap sums the
positive parts of the degrees minus one. In the table
$r\le2$, with $r=0$ whenever there is a pair or two triples.

Call pairs and triples short. Suppose at most one short row
remains and a remaining four-set meets a retained mark. Use
that four-set as the extra row. With no pair use
[two marks](Upper-25-Two-Marks.md#theorem). Every ordinary
six-set contains an allowed site since it cannot contain
three rows with overlap at most two, and any two contained
rows must meet. With a pair we will retain distinct marks
and an ordinary pair, so use the
[short row theorem](Upper-25-Short-Row.md#theorem).
These theorems require at least $l-6$ unprescribed names.

We will also encounter $a$ distinct unit marks occurring only
in two copies of the set of all marks. When $a=3$ these are
the two triples at $l=15$. Pay one mark by one copy. Every
now ordinary point belongs to a remaining row, including
the paid point in the other copy. When $a=4$, pay two marks
by the two copies. The only ordinary points outside the remaining
rows are the two paid points, since every originally ordinary
point belongs to a row. Each remaining four-set $T$ with
either paid point $u$ requires one name on $T+u$. Indeed
here $r\le1$, so $T$ contains no other row, and neither
dropped copy occurs there. Thus in these cases apply
[four protected rows](Upper-25-Four-Protected.md#theorem),
or [two triples](Upper-25-Two-Triples.md#theorem) in case
two ordinary triples remain. The same six-set check applies
where needed and the rows are disjoint in the pair case.

## Finding a payment

First take $a=3$. Pay a short row if one meets a mark.
Otherwise, if there are fewer than two short rows, pay an
incident four-set at the double point if present and at any
mark otherwise. In this latter situation the retained marks
are distinct and at least one four-set still meets them.
When paying a short row the only way for all retained marks
to miss the four-sets is that every retained point was
originally single and belonged to two short rows. Thus there
were three distinct marks and two triples. If the paid mark
belongs to a four-set, exchange it with either retained mark,
paying the same row. Otherwise all marks lie only in the
two copies already treated.

Next let $a=4$, setting aside two short rows both avoiding
the marks. Suppose first there is a double point. Pay one
of its units and one single unit, retaining a unit at the
double point. It has degree at least three originally.

* If two short rows meet marks and both meet only the double
  point, instead pay both units there. The two retained single
  points have incident four-sets.
* If two short rows meet marks and one meets the double
  point, outside the preceding case pay both rows at different
  points including the double. If neither meets the double,
  pay one at a single point and a four-set at the double.
* If just one short row meets marks, pay it at the double
  when possible and otherwise at a single point. Make the
  other payment by a four-set. If no short row meets marks,
  use two distinct four-sets.

Thus except in the first case the retained unit at the double
point still has an incident four-set. Any remaining pair is
ordinary.

Finally take four distinct unit marks, still setting aside
two short rows both avoiding the marks. Use both short rows
if both meet marks and can pay distinct units. If both meet
only the same mark, pay one there and use an incident four-set
at another mark. If just one short row meets marks, pay it,
and use a four-set at another mark. In this case every
other mark has an incident four-set. If all marks miss the
short rows, use two four-sets, possible since every mark
has degree at least two.

If no remaining four-set meets a retained mark, both retained
marks occur in both paid rows since they occur in no remaining
short row. Exchange a paid mark with a retained mark if that
paid mark belongs to a remaining four-set. In the case of
two short rows meeting only the same mark, this exchange is
unnecessary since a retained mark originally belongs to two
four-sets. Thus after exchange any remaining pair is still
ordinary. If no exchange is possible the marks occur only
in the two paid rows, giving the two copies already treated.

## Keeping both triples

It remains to treat two short rows avoiding the marks.
These are ordinary triples at $l=15,18$. Since $r=0$, their
points lie in no other rows. Every marked point occurs in
exactly one more four-set than its weight. After paying down
to two distinct units the four ordinary parts are disjoint.
We seek a retained four-set containing exactly one of the
retained marks, so that [two triples](Upper-25-Two-Triples.md#theorem)
applies.

With a double point, keep a unit there and one single. Their
incidence lists in the four-sets have sizes three and two.
Protect a row on the first list outside the second. At
fifteen simply pay the other unit at the double point by
another row. At eighteen first pay the other single by an
incident row distinct from the protected one, then the
other unit at the double point by a third row.

With distinct unit marks regard each as an edge joining its
two incident four-sets. At fifteen, if two edges are different
retain them. Pay the other mark by either of its rows. At
least one of the two or more rows belonging to just one
retained edge remains. If all edges coincide, pay one mark
by one of the two common rows. The other common row meets
both retained marks and the third row is ordinary, also
covered by the theorem at fifteen.

At eighteen, if all edges coincide we have the two copies
already treated. Otherwise choose two distinct edges to
retain. For any row $v$ in their symmetric difference try
paying the two other marks by different endpoints avoiding
$v$. This fails only if both paying edges coincide and
contain $v$, since each edge has at least one available
endpoint. Failure for all $v$ implies that the equal edges
contain the whole symmetric difference. Thus they are
exactly that difference, distinct from each original retained
edge. Now retain one original edge and one of the equal
edges. The two new paying edges are different, so the payment
works for any row in the new symmetric difference. This
finishes the proof.
