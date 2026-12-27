# Forcing the large classes to have unmarked centers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In the [opposite-prescription setting](Upper-25-Adaptive.md#theorem)
after singleton deletion, **$t\le a+2$**. Equivalently the number
$z$ of unprescribed names is at least $l-7$.

Suppose $t=a+3$, so $z=l-8$. The
[four-reserve calculation](Upper-25-Adaptive.md#replay)
leaves the following seven possibilities. Here $T$ lists the
prescription sizes, $r=\sum_{k\in T}k-l-a$ counts excess
incidences over $1+e_y$ at the points, and $B$ is the
[shortfall allowance](Upper-25-Quartic-Budget.md#orders-and-weights-after-the-deletion)
from Hilton–Milner size for the $z$ unprescribed completions.

| $l$ | $a$ | $T$ | $r$ | $B$ |
|---:|---:|---|---:|---:|
| 15 | 3 | 222444 | 0 | 1017 |
| 16 | 4 | 2222444 | 0 | 912 |
| 17 | 4 | 2223444 | 0 | 1446 |
| 17 | 4 | 2224444 | 1 | 1368 |
| 17 | 4 | 2233344 | 0 | 1160 |
| 18 | 4 | 2224444 | 0 | 2508 |
| 21 | 5 | 22244444 | 0 | 3671 |

## Which pairs can meet marks

At any stage after paying units by distinct incident prescriptions
write
$$
 D=\sum_K(4-|K|)+\sum_y(d_y-1-w_y)_+ ,
$$
with the current prescriptions, degrees and weights. We use
$D\ge5$ while at least two units remain and $D\ge6$ while
at least three remain. The first assertion and its persistence
are the [four-unit bound](Upper-25-Shortfall.md#four-shortfall-units).
For the second apply the [five-unit proof](Upper-25-Shortfall.md#five-shortfall-units)
at the current stage. Its use of $l=3a+7$ at $D=5$ is solely to
ensure at least three units, so every next payment must preserve
$D\ge5$. The rest uses only the positive parts of the current
excesses and applies even if some degrees have dropped below
$1+w_y$.

Initially $D=3a+12-l$. A pair payment decreases $D$ by at least
two. At $l=15,18,21$ it would give $D\le4$ with at least two
units left. At $l=17$ it would give $D\le5$ with three left.
Thus at these orders **every pair avoids the marks**. At $l=16$
two pair payments would give $D\le4$ with two units left. In
particular at most one pair consists entirely of marks, since
two such pairs could pay at distinct endpoints.

At $l=15$ choose an edge inside each prescription to form a
linear forest. The pairs are disjoint. With a double mark each
four-set has at least two unmarked points, each occurring only
once. Otherwise every prescribed degree is at most two. When a
four-set is processed all its points have forest degree at most
one, so two lie in different components and we may join them.
Complete to a cycle. Its stable sites have no prescription and
need eight names by the [three-unit price at fifteen](Upper-25-Quartic-Budget.md#three-units-on-thirteen--and-fifteen-cycles),
contradicting $z=7$.

## Paying one large class

Let $l\ge16$. Call an unprescribed completion large when its
size exceeds the triangle size. We claim that **any point of
maximum degree of a large completion is unmarked**.

Otherwise pay a unit at that point using the completion, leaving
its exceptions to be avoided. Pay further units by incident
prescriptions until no such payment is possible. At least two
prescription payments are possible. Indeed at least three units
were left after the first payment by the completion. Every point
still carrying weight then had at least two incident prescriptions,
of which the first prescription payment uses only one.

At any point with residual weight there are now no incidences.
At all other points the original weight was paid in full. Thus
the remaining prescriptions have total overlap
$$
                     \sum_y(d_y-1)_+\le r+1 ,
$$
since only the first payment could pay weight without removing
an incidence. Choose one edge per remaining prescription.
When $r=0$ this gives a linear forest with at most one vertex
of degree two. When $r=1$ the list initially consisted of three
unmarked pairs and four four-sets. The pairs alone have overlap
at most one by the original degree bounds on unmarked points.
In every remaining four-set choose two points occurring only
there, possible since at most two points have degree above one.
Again the forest has at most one vertex of degree two.

The [exceptions](heavy.md#two-four-sets-suffice-above-triangle-size)
either share a triple or number at most two. In the first case
we can put an edge in the triple as well. If it has none yet,
at least two points are of degree at most one. If no two such
points lie in different components, they must be the two ends
of one path. Its only possible internal vertex is the third
point of the triple, so the triple already has an edge.
In the second case put an edge in each exceptional five-set by
the [linear forest lemma](five.md#a-general-cycle-lemma).
There are at most $t-2\le6$ edges before the first and at most
seven before the second.

Complete the paths to a cycle. On its stable five-sets the paid
names can only meet demand counted in the paid units. No other
prescribed names are available. The remaining $z-1=l-9$ names
must supply at least one name everywhere, contradicting Schrijver.
This proves the claim.

## Deleting without touching weight

Reserve the four largest prescriptions. Each of the other $a-1$
prescriptions can be assigned to an unmarked point. At sixteen
reserve the possible all-marked pair. In the list $2233344$ at
seventeen, some triple has an unmarked point since the marked
points have at most eight incidences in total. Similarly for
$22244444$ at twenty-one some four-set has an unmarked point
since the marked points have at most ten incidences. All other
assignments use pairs known to be unmarked.

Choose $j=l-s-a+1$ large completions, with $s$ in the table.
There are enough. If fewer, the total shortfall is at least
$(z-j+1)(H_l-K_l)$, with $H_l$ the Hilton–Milner and $K_l$ the
triangle size. Each lower bound exceeds the corresponding $B$.

| $l$ | $s$ | $j$ | $H_l-K_l$ | Shortfall if fewer |
|---:|---:|---:|---:|---:|
| 16 | 12 | 1 | 220 | 1760 |
| 17 | 12 | 2 | 308 | 2464 |
| 18 | 11 | 4 | 416 | 2912 |
| 21 | 11 | 6 | 880 | 7040 |

Delete all the assigned points and the chosen centers, padding
with unmarked points to $l-s$ deletions if some coincide.
There are enough unmarked points since $a\le s$. The remaining
$z-j=s-9+a$ unprescribed names must meet demand one plus the
full original weights, apart from the extensions of the four
reservations and the exceptions of the $j$ completions.
By the [exception bounds](projection.md#longer-lists) each
completion costs at most four individual sites or a four-set
and one individual site.

At $s=11$ all four reservations are four-sets. There are at
most $4\cdot7+6\cdot8=76$ losses, contradicting the
[eleven-point theorem](losses-eleven.md#theorem).

At $s=12$ apply the [mixed table](mixed-lists.md#theorem).
For $2444$ at sixteen one completion adds four individual sites
or a four-set and one site. The allowances for three and four
four-sets beside a pair are nine and seven sites. At seventeen
the reservations are $3444,4444,3344$. If $i=0,1,2$ of the
two completions cost a four-set, the individual sites number
at most $8-3i$. The allowances for the three lists, in that
order of $i$, are $(15,11,7)$, $(18,13,\text{--})$ and
$(11,7,3)$. In the missing entry we have six four-sets and
two sites. Treat one four-set as its eight individual extensions,
leaving ten sites beside five four-sets, within the allowance
of thirteen. In each case a matching loses at most nine
incidences, contradicting [ten losses](ten-losses.md#theorem).
This excludes all seven profiles.
