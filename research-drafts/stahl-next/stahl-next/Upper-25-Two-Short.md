# Two short rows and four units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In the [opposite-prescription setting](Upper-25-Adaptive.md#theorem)
with residual weight four, the following two profiles are
impossible. In each, $z=l-7$ names have no prescription.

| Order $l$ | Prescriptions | $z$ | Shortfall allowance $B$ |
|---:|---|---:|---:|
| 16 | 224444 | 9 | 1352 |
| 17 | 234444 | 10 | 2040 |

Call the first two prescriptions short. The sum of sizes is
$l+4$, so each point has prescribed degree exactly one plus
its weight. In particular the originally unmarked points occur
just once each.

## When a short row meets a mark

Pay two units by distinct incident prescriptions, retaining two
distinct unit marks. If we can use both short rows, the remaining
four-sets have disjoint ordinary parts. Indeed at every point
other than the two retained marks all its units were paid by
incident rows. Apply [two-column majority](Two-Column-Majority.md#theorem)
on sites avoiding the remaining rows. These sites require at
least $l-6$ unprescribed names.

Suppose at least one short row meets a mark and both cannot
be used this way. We can pay one short row and one four-set
so that a remaining four-set meets a retained mark, and the
remaining short row has at least one ordinary point.

* With four unit marks, if only one short row meets marks,
  pay it. Protect a mark outside it, possible since the
  row has size at most three. Pay another mark by an incident
  four-set. The protected mark retains an incident four-set.
  If both short rows meet marks they meet only the same
  single mark, or we could pay both. Pay one there, then
  use an incident four-set at another mark. Each of the
  retained marks still has an incident four-set.
* With a double mark, if both short rows meet marks neither
  can meet the double. Otherwise the two payments could use
  one unit there and any available unit of the other row.
  Pay one short row at a single mark and pay a four-set at
  the double. If only one short row meets marks, pay it at
  the double when possible, and otherwise at a single mark.
  Use a four-set for the other payment, ensuring at least
  one payment at the double and keeping a unit there. It
  has degree three originally and retains an incident four-set.

In every case the ordinary parts are disjoint after payment.
Use a four-set meeting a retained mark as the extra row.
It has at least two ordinary points. With a pair use the
[short row theorem](Upper-25-Short-Row.md#theorem).
With a triple use [two marks](Upper-25-Two-Marks.md#theorem),
since a six-set of ordinary points cannot contain two
remaining rows. Again $l-6$ names are necessary.

## Forcing two payments

It remains to treat two short rows avoiding all marks. They
are disjoint and meet no other prescription. Call a completion
of an unprescribed name large if it exceeds triangle size.
At a maximum-degree point its exceptions either share a triple
or number at most two, by [the exception theorem](heavy.md#two-four-sets-suffice-above-triangle-size).
On a restriction they cost at most four sites or a four-set
and one site, by the [longer list bound](projection.md#longer-lists).

Write $j=z-6$. There are at least $j$ large completions. Indeed
seven classes at or below triangle size would cost seven times
$220$ at sixteen and seven times $308$ at seventeen in the
[shortfall budget](Upper-25-Quartic-Budget.md#orders-and-weights-after-the-deletion),
exceeding $B$. Reserve the four four-sets.

* If at least $j+1$ large completions are available, select
  $j+1$ of them and take target order $s=11$. There are at
  most $4\cdot7+5\cdot8=68$ losses on any eleven points,
  fewer than the [required 85](losses-eleven.md#theorem).
* If exactly $j$ are available, select them and take $s=12$.
  After the six small classes the remaining budget is at most
  $32$ or $192$ respectively. A completion other than
  Hilton–Milner costs at least $83$ or $119$ respectively,
  by the [second size bound](five.md#normalization-and-capacities).
  Hence at most one large class is of this kind. Including
  the reservations, we have at most five four-sets and seven
  individual sites. The [mixed table](mixed-lists.md#theorem)
  gives at most nine losses on one matching, fewer than
  [required](ten-losses.md#theorem).

In both cases the number $b$ of unselected unprescribed names
is $s-6$. Assign each short row to a point in it and each
selected completion to a maximum-degree center. By the
[signed count inequality (2)](Upper-25-Adaptive.md#the-sum-of-the-smallest-signed-counts)
these assignments leave at most $b+8-s=2$ units unpaid. Since
the short rows meet no marks, two of the selected completions
can pay two units at their centers.

## Completing the forest

Pay these two units. Pay the other two by distinct incident
four-sets, possible greedily since every mark initially has
degree at least two and no prescription has been used yet.
The remaining four prescriptions admit a matching of four
internal edges. Use the two short rows first. The other two
are four-sets disjoint from the short rows, so one may
choose a pair in one and then a disjoint pair in the other.

Add an edge inside each common exception triple of the two
paid completions, then inside each individually charged
exception, skipping any set already hit. This can be done
while keeping a linear forest.

For the first triple use two points in different matching
components. For the second triple, at most one component has
more than one edge. Any such path has length at most three, with
at most two internal vertices, adjacent if both present.
A triple without an edge
therefore has at least two points of degree at most one.
If no two such points are in different components, they are
the two ends of the long path and the third point is internal,
again giving an edge. For the individual five-sets there
are at most four additions altogether, so each addition
has fewer than eight preceding edges. Apply the
[linear forest lemma](five.md#a-general-cycle-lemma).

Complete to a cycle. On its stable sites each paid class can
contribute only through its paid unit and no remaining
prescription can contribute. The other $z-2=l-9$ names would
supply ordinary coverage, contradicting Schrijver. This proves
the theorem.
