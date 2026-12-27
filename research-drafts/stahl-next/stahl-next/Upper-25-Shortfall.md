# Residual order versus the number of prescriptions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In the [opposite-prescription setting](Upper-25-Overlap.md#result),
with $t$ prescriptions, order $l$ and weight $a$ after singleton
deletion, we have
$$
                      l\le 3a+8 ,\qquad l\le 3a+6\quad(t=a+3,\ l\ge14) .
$$
For $t=a+3$ and every $v$ of positive residual weight one may pay
any collection of units by distinct incident prescriptions,
keeping a unit at $v$. Write $\mathcal P$ for the prescriptions
left and $d_y,w_y$ for the new incidence degrees and weights. Then
$$
       \sum_{K\in\mathcal P}(4-|K|)+
          \sum_{y\ne v}(d_y-1-w_y)_+\ \ge\ 2.                 \tag{1}
$$
If at least two units remain, the stronger bound
$$
        \sum_{K\in\mathcal P}(4-|K|)+
          \sum_y(d_y-1-w_y)_+\ \ge\ 3                         \tag{2}
$$
holds, summing over all points.

## First bound

We first prove $l\le3a+9$. The [two-representative argument](#two-ordinary-representatives-per-prescription),
[four-unit argument](#four-shortfall-units) and [five-unit argument](#five-shortfall-units) give the stated bounds.

By [the overlap bound](Upper-25-Overlap.md#result), $t\le a+3$.
If $t\le a+2$, the incidence condition $l+a\le4t$ already gives
$l\le3a+8$. Henceforth $t=a+3$, so $z=l-8$.

Each further payment preserving a unit at $v$ can only decrease
the left side of (1). Indeed at its center degree and weight
decrease together, and at other points only degrees can decrease.
Continue to pay until every point other than $v$ either has zero
weight or belongs to no prescription. Ignore all further demand
above one unit of mark at $v$. The second sum now counts the
occurrences to be dropped to make the prescriptions disjoint away
from $v$. If the left side were at most one, after these drops we
would have only four-sets and at most one triple. Their rows on
the ordinary points, marked when the original prescription
contains $v$, meet the [one-column theorem](Upper-25-One-Column.md#theorem).
It requires $l-7$ unprescribed names, a contradiction.

Suppose now that at least two units remain and (2) fails.
By (1) every marked point has zero positive excess. We may make
any further single payment, choosing the protected point $v$ at
a surviving unit. This payment cannot reduce (1), so each
prescription meeting a marked point has size four and every
unmarked point of such a prescription occurs only there. All
short prescriptions and excess occurrences lie in a separate
unmarked part.

Pay greedily as before with one protected unit at $v$. Discard
repeated occurrences outside $v$ so the prescriptions are disjoint
away from $v$. Shortenings from size four total at most two and
occur only in the separate unmarked part. Thus every remaining
prescription has size at least three, or one ordinary pair occurs
and all others have size four. The
[seven-point alternation theorem](Upper-25-Alternating.md#theorem)
now requires $l-7$ unprescribed names in either case. This proves
(2). At the start, every $d_y-1-e_y$ is nonnegative, so the
left side of (2) is $4t-l-a$. The order bound follows.

## A test after arbitrary payments

For $t=a+3$, make any payments protecting one unit at $v$, then
discard all further weight. Some sublist $\mathcal L$ of the
remaining prescriptions must satisfy
$$
    \left|\left(\bigcup_{K\in\mathcal L}K\right)\setminus\{v\}\right|
         < 3|\mathcal L|-\#\{K\in\mathcal L:v\in K\}.
$$
Indeed otherwise Hall gives disjoint triples and marked pairs
on the ordinary points contained in the corresponding blocks.
These are enough for the first case of the alternation theorem.

## Two ordinary representatives per prescription

In fact **$l\le3a+8$**. We prove that if $t=a+3$, the left side
of (2) is at least four already before any payments. Put
$$
       D=\sum_K(4-|K|)+\sum_y(d_y-1-w_y)_+
$$
at any stage of the payments. This quantity never increases.
Suppose initially $D\le3$. Any single first payment is possible
if the prescription contains the marked point being paid. It
leaves some weight since $a\ge2$. By (1) it cannot decrease $D$
by two or more. In particular no initial pair can meet a mark.

Protect a unit at $v$ and pay all possible further units.
At other points positive weights now have no incident prescription,
so $D$ bounds the cost of shortening all remaining prescriptions
to make them disjoint outside $v$, counting from size four.
More precisely for any sublist $\mathcal L$ of $k$ remaining
prescriptions with $h$ of them containing $v$,
$$
       4k-h-\left|\left(\bigcup_{K\in\mathcal L}K\right)
                            \setminus\{v\}\right|\le D\le3.
$$
The left side counts the original deficits of those prescriptions
from size four plus their overlaps outside $v$.

We claim two distinct ordinary representatives per prescription
can be chosen disjointly, with ordinary here meaning different from
$v$. Indeed any violation of Hall's condition requires
$2k+1-h\le3$, hence $k\le2$. Each single prescription has
the required two points since no pair contained $v$. For $k=2$
both prescriptions $U,V$ must contain $v$ and $|U\cup V|\le4$.
Each point of $(U\cap V)-v$ has positive excess at this stage,
hence also at the start. Paying $U$ first at $v$ would decrease
$D$ by at least
$$
          4-|U|+|U\cap V|-1=3+|V|-|U\cup V|\ge2,
$$
impossible. This proves the claim.

Keep those representatives, keep $v$ wherever present, and assign
each remaining ordinary point of the union to one prescription
containing it. The total shortening from size four is at most
three. All remaining prescriptions have size at least three except
possibly one ordinary pair. In that case at most one other
prescription has size three. The
[pair and triple theorem](Upper-25-Pair-Triple.md#theorem)
and [seven alternating points](Upper-25-Alternating.md#theorem)
therefore require $l-7$ unprescribed names in every case, a
contradiction. Initially $D=4t-l-a$ and $t=a+3$ in this argument,
giving the sharper order bound.

## Four shortfall units

With $t=a+3$ we in fact have **$l\le3a+7$**. At every stage
protecting a unit at $v$, the left side of (1) must be at
least three. Otherwise pay greedily and shorten to disjoint
sets away from $v$ as in the proof of (1). The total shortening
from size four is at most two. The only case not already covered
by [seven alternating points](Upper-25-Alternating.md#theorem)
is a pair containing $v$ beside four-sets, excluded by the
[single marked singleton trace](Upper-25-Two-Pairs.md#a-single-marked-singleton-trace).

Suppose initially $D\le4$. By this strengthening each single
first payment reduces $D$ by at most one. No pair can meet a mark.
Protect $v$ and pay greedily. We show again that every remaining
prescription can be given two distinct ordinary representatives
simultaneously. In the preceding notation a violation requires
$2k+1-h\le4$, hence $k\le3$.

* At $k=1$ use the exclusion of pairs through $v$.
* At $k=2$ some $U$ contains $v$ and the other $V$ has at least
  two ordinary points, with $|U\cup V|\le4$. The decrease in $D$
  by taking $U$ first at $v$ is at least
  $4+|V-v|-|U\cup V|\ge2$.
* At $k=3$ all three contain $v$ and have at most five ordinary
  points together. A triple must have both its ordinary points
  private, or paying it first at $v$ would decrease $D$ by at
  least two. It then leaves only three points for the other
  two prescriptions, the preceding contradiction. With three
  four-sets each can contain at most one repeated ordinary
  point, by the same payment test. This would give six private
  points.

Here repeated ordinary points in the remaining list still have
positive excess at the start, as before. Thus the representatives
exist. Keeping them and distributing all remaining ordinary points,
we obtain prescriptions disjoint outside $v$, with total shortening
from four at most four. Any size-two prescriptions are ordinary.
There can be at most two, with only four-sets beside them if
there are two. Apply [the two-pair theorem](Upper-25-Two-Pairs.md#theorem)
or, with no pair, [seven alternating points](Upper-25-Alternating.md#theorem).
This contradicts $z=l-8$, and proves $D\ge5$ initially, as claimed.

## Five shortfall units

For $t=a+3$ we have **$l\le3a+6$** whenever $l\ge14$.
Indeed the preceding bound $D\ge5$ applies at any stage with
at least two weight units left. The proof uses only that a first
payment there must leave $D\ge3$ and the prescribed sets all
have size at least two. It does not require a lower bound on
the current incidence degrees.

Suppose initially $D=5$. Since $l=3a+7$ we have $a\ge3$.
Paying any incident prescription at a mark cannot decrease $D$.
Consequently all prescriptions meeting marks are four-sets,
with all their unmarked points private. Moreover a point of
positive excess among the marks occurs only in prescriptions
containing no other mark, or a payment at another mark would
remove an excess.

Protect a unit at $v$ and pay greedily as before. In prescriptions
that originally met marks, each repeated point other than $v$
has positive original excess. Therefore each such prescription
contains at most one such repeated point. Distribute those
occurrences to remove overlap off $v$, shortening each prescription
by at most one. This part is disjoint from all the prescriptions
that originally contained no marks.

For the latter prescriptions seek two representatives each.
If this is possible keep them and distribute remaining occurrences
as before. The shortening from size four in the whole list is at
most five. Thus there are at most two pairs, both ordinary, and
if there are two then at most one further triple. The
[two-pair theorem with a third block](Upper-25-Two-Pairs.md#a-third-block)
and the preceding cases exclude all these possibilities.

If Hall fails on $k$ unmarked prescriptions, then $k\ge2$ and
their total shortfall including overlap is at least
$4k-(2k-1)=2k+1$. Thus $k=2$, and those two prescriptions
cover exactly three points. All five shortfall units are used.
Every other prescription has size four with no overlap outside
$v$, and avoids these three points. Inside the two prescriptions
choose two distinct pairs sharing a point, possible since their
union has size three. This contradicts
[the touching-pair price](Upper-25-Two-Pairs.md#touching-pairs).
