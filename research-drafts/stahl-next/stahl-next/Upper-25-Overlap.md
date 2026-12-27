# Paying units before counting overlaps

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [opposite-prescription setting](Upper-25-Quartic.md#result),
write $t$ for the number of nonsingleton prescriptions. After the
singleton deletion the residual weight satisfies $a\ge2$.
Then **$t\le a+3$**. In particular the number $z$ of names with
no prescription is at least $l-8$ on the remaining $l$ points.

## Numerical inputs

Assume $q=t-a\ge4$ and put
$$
                   r=\sum_{K\in T}|K|-l-a ,
$$
where $T$ is the list of prescribed sets. This counts the excess
incidences over the pointwise lower bounds $1+e_y$.
Run `leancap-run python3 -B upper25_overlap.py`
([source](upper25_overlap.py)). After the
[cycle and reserve tests](Upper-25-Quartic-Budget.md#reserving-four-names)
without using the extra stable price at thirteen, the numbers of
numerical profiles are as follows.

| $q$ | $r=0$ | $1$ | $2$ | $3$ |
|---:|---:|---:|---:|---:|
| 4 | 34 | 24 | 6 | 2 |
| 5 | 22 | 15 | 6 | 1 |
| 6 | 4 | 1 | 0 | 0 |

In the eight profiles with $q=4$ and $r\ge2$, there are three
pair prescriptions. All others have size four with at most
one triple, and that only for $r=2$.

## Paying and choosing edges

Pay units of weight by incident prescriptions until no further
payment is possible. Use eligible pairs first. With $u$ units
unpaid we have $q+u$ prescriptions and $l-5+u$ names.
At every point of positive remaining weight there are no remaining
incidences. At each other point $y$ at least $e_y$ of the original
incidences have been removed. Consequently the total overlap
$$
                  \sum_y (\deg(y)-1)_+
$$
of the remaining prescriptions is at most $r$. Here $\deg(y)$
counts prescriptions through $y$. Choosing one internal edge per
prescription and ignoring repeated edges cannot increase overlap.

If these edges form a linear forest, complete it to a cycle.
Only $z=l-5-q\le l-9$ names remain on the stable sites, impossible
by Schrijver even ignoring the marks. This settles $r\le1$. For
$q\ge5$ we may also delete a point and still have too few names.
With overlap at most three, one deletion always suffices. A
vertex of degree at least three uses at least two overlaps, so
deleting it leaves at most one. If the maximum degree is two,
there is at most one cycle.

Take $q=4$, $r\ge2$. We need only consider an obstruction among
the pair prescriptions themselves. Indeed if some remaining
four-set has at least three points shared with other prescriptions,
drop two such points in choosing its edge, leaving overlap at most
one. Otherwise use two unshared points in each four-set. For the
possible triple, if any point is shared we can avoid it and again
leave overlap at most one since $r=2$. Hence unless already
finished the three pair edges give a triangle or a claw. They
are all unmarked in the weights before these payments, since we
gave eligible pairs priority.

## The triangle

A triangle requires $r=3$. Return to the situation before paying.
On every five-set containing the triangle the three pairs already
account for three potential payments. This forces a loss of at
least $2-e(S)$ in the capacity count, allowing a negative bound
when necessary. Summing gives
$$
          L=2\binom{l-3}{2}-a(l-4).
$$
Thus the [four-reserve test](Upper-25-Quartic-Budget.md#reserving-four-names)
can use the reduced shortfall allowance $B-L$. The script checks
that the test to eleven succeeds in both rows.

| $l$ | $a$ | $z$ | $B$ | $L$ |
|---:|---:|---:|---:|---:|
| 16 | 3 | 7 | 769 | 120 |
| 19 | 4 | 10 | 1707 | 180 |

## The claw

Again return to the situation before paying. Delete the
unmarked center of the claw, dropping all prescriptions meeting it.
At the other points, the sum of the positive parts of the excess
over $1+e_y$ for the remaining prescriptions is at most $r-2$,
since the center alone used two. Among the remaining prescriptions
pay units greedily until one unit is left or no further payment is
possible. Keep just one unpaid unit, at a point $v$.

As before, the total overlap away from $v$ is at most $r-2$.
In fact each such point either had all its units paid or lost
all its occurrences. Drop a repeated occurrence if needed to make
the prescriptions disjoint outside $v$. This is needed only for
$r=3$, when no original triple was present. We have only four-sets
and at most one triple. Shrinking a prescription can only enlarge
the list it serves.

For $l\ge14$ apply [the one-column theorem](Upper-25-One-Column.md#theorem)
on $l-1$ points, using prescriptions through $v$ as marked traces
after dropping $v$ and the other prescriptions as ordinary blocks.
The $z=l-9$ names without prescriptions must pay the remaining
demand. The theorem requires at least $l-8$.

At $l=13$ we have $a=2$ and $r=2$. Just delete the center, without
paying any units. At most three prescriptions remain, all of
size at least three, and they can be hit by a matching. Take a
shared pair first if available, or use Hall's theorem with two
representatives each. On this matching only four unprescribed names
are left, contradicting [ten losses](ten-losses.md#theorem) at
remaining weight two.
