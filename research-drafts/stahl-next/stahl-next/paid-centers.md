# Removing a center with the classes that paid for it

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) of the last
rank-five residue **every weight is at most three**. Consequently
the joint test for all orders and all folds is now
$$
               \chi_{16}(KG(n,5))=4n-8\qquad(16\le n\le31).
$$
Indeed complete the weights to three by adding stars. We use
the [bounds on the first order and mass](five.md#theorems), the
[four-mark theorem](four-marks.md#theorem) and the
[price at fifteen](unpaid-fifteen.md#theorem).
The calculation below works on the full interval $16\le n\le36$
with $W\le16$. It does not need earlier tests of the largest
weight or the link at a chosen point.

The idea is to charge the same list twice at different orders.
A long list of exceptions would be expensive to discard on twelve
points. While still present at an intermediate order, it decreases
the size of its class. This pays for a bound on the **number** of
long lists that can occur in the later deletion.

## Charges on any smaller ground

Take a saving by $n-9+W$ maximal nonstar intersecting classes for
demand $1+e(S)$ with integer weights of sum $W$. Set
$A_m=\binom{m-1}4$ and use the [size bounds $T_i(m)$](five.md#normalization-and-capacities).
A charge at order $m$ is $A_m$ minus the retained size.
Use the [classification above triangle size](link.md#keeping-the-number-of-exceptions-in-the-price-table)
on the **original** ground. An exception is a member missing
the chosen maximum-degree center.

| Count | Original class | Size on any $m$ points, $12\le m\le n$ | Exceptions on $s\ge9$ points |
|---|---|---:|---:|
| $j$ | At or below triangle size | See below | — |
| $d$ | Large, at most three common points of the exceptions | $T_3(m)$ | $s-3$ |
| $a$ | Large, four common points | $T_4(m)$ | $s-4$ |
| $u$ | Hilton–Milner | $T_5(m)$ | 1 |

For the small classes use triangle size at $n$ and
[the projection bound](projection.md#theorem) `small_charge(n, m)`
for their charge at $m<n$. For the other classes the last column
follows since [five or more exceptions](projection.md#longer-lists)
all but at most one contain a fixed four-set. Thus if the center
is absent the size bounds hold immediately.

Suppose the center survives. A Hilton–Milner class has its usual
bound. If its one exception loses a point then the size is at most
$A_m-\binom{m-5}4$, a further charge of $\binom{m-6}3+1$.

Call a class counted in $a$ **long** if it originally had at least
three exceptions. Its size is at most
$$
 A_m-\binom{m-5}4+m-5=T_4(m)-\delta_m,\qquad
 \delta_m=\binom{m-7}2+2-(m-5)>0.
$$
Indeed if any exception loses a point, its projection forbids
at least $\binom{m-5}4$ four-sets at the center and at most
$m-5$ exceptions remain. If all $g$ survive, a four-set off
the common trace must contain all $g$ other points. This adds
at most $\binom{m-5-g}{4-g}+g\le m-5$ including the exceptions,
using zero for a negative lower index. For $g=2$ the same count
gives $T_4(m)$. The long bound also holds with the center absent.

For a class counted in $d$, if an original exception projects
to at most three points, at least $\binom{m-4}4$ four-sets are
forbidden. If it projects to four points, another exception misses
a point of those four. Thus at least
$\binom{m-5}4+\binom{m-7}3$ are forbidden, by using the missed
point in the second term. In either case adding even $m-3$
exceptions leaves size at most $T_3(m)$.

If all survive, two exceptions suffice when there are just two.
Otherwise they have a common triple. Their remaining pairs either
form a triangle or include two disjoint edges, since no point is
common to all the pairs. In the triangle case two exceptions give
the $T_4(m)$ bound. The third forbids at least $\binom{m-7}3$
new four-sets using the common point of the first two edges.
Adding the third exception leaves size at most $T_3(m)$. In the
other case the two disjoint edges give $T_3(m)$ already. A third
edge forbids at least $\binom{m-8}2$ new four-sets, by including
one point of each disjoint edge outside the third and avoiding
the third exception. This covers all $g-2\le m-6$ further
exceptions, since the center is retained. The checker compares
the numerical bounds for every $m$.

## Assigning classes to marks

Suppose some point $x$ has weight at least four. At least five
points have positive weight, so $W\ge8$. At each point use one
weight unit per class centered there until the weight or the
classes run out, considering the $u$ classes first, then the $a$
classes only. Write $k,f$ for the respective numbers assigned,
$U=u-k$, $V=a-f$ for those left unassigned. We have $k+f\le W$.

By [repair](repair.md#one-exception) a Hilton–Milner center of
positive weight needs five other points of at least that weight.
In particular $x$ cannot be such a center, and for $W\le11$ all
such centers have weight one. For $W=12$ a center of weight two
would also require all six points to have weight exactly two,
impossible here. A center with four common points of the
exceptions needs at least two other points of at least its
weight. Indeed with just one such possible survivor, the
[last repair](repair.md#exceptions-through-a-common-trace) requires
all four common points to be at least as heavy. Thus at $W\le11$
no assignment occurs at $x$, and $k+f\le W-4$.

Use the following bounds.

* $W=8$ gives $k=f=0$ by the
  [exclusion at five positive points](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
* $W=9$ gives $k\le1$ by the [six-point result](two-hm.md#theorem).
  If $k=1$ then $f\le1$ by [moving the center](moving-hm.md#theorem).
  In case $k=f=1$ there is **no second** Hilton–Milner class at
  the marked center. Indeed [transfer the other exceptions](moving-hm.md#transferring-the-other-exceptions)
  of the class at the second unit using just one Hilton–Milner
  class at the first. A duplicate survives and gives two unit
  centers, impossible.
* $W=10,11$ give $k\le3,4$ respectively by the
  [six-point blocks](thin-three.md#six-point-blocks-of-unit-centers),
  since the support size is at most $W-3$.
* $W=12$ gives $k\le6$. Only support nine needs an argument.
  If seven unit centers are chosen, their six-point blocks
  each omit at most three of the centers. As in the block proof,
  a block containing another chosen center agrees with its block,
  since the two five-point exceptions meet on nine points.
  Each group thus contains at least four of the seven centers.
  One block cannot contain all seven.
* For larger $W$ use just $k\le W-4$.

In the cases $W=9,10$ all assigned centers are units with one
possible exception. At $W=10$ with two further double marks, a
double mark can pay for two classes counted in $a$. The support
then has size five, $k=0$ and $f\le4$. In all other cases a
second point of weight at least two besides $x$ is unavailable
to a proposed double center.

### Three marked Hilton–Milner centers

At $W=10,k=3$ the support has size seven. All three centers
and **all** their Hilton–Milner classes use the same six-point
block. Indeed choose one class per center arbitrarily. Distinct
blocks would omit the other groups' centers, so each group
contains at least two of the three centers. Varying any one choice
proves the assertion for all classes.

At most one unassigned Hilton–Milner class can have a marked
center. Otherwise two of the three centers together have at least
four such classes counting the assigned ones. Delete these two
points and four classes. All four exceptions disappear since each
contains the other center. This gives a saving two orders lower,
contrary to minimality of the first order.

## Removing the unassigned classes

Select $i\le U$ unassigned Hilton–Milner classes and $t\le V$
unassigned classes counted in $a$. Delete their centers, padding
with ordinary points to remove exactly $i+t$ points. Remove also
the assigned classes at the deleted centers. These pay for
**all** the weight there. For a bound one may also remove other
assigned classes, erasing one weight unit for each at its center.
Padding is possible whenever the retained order is at least the
remaining support size.

On $w=n-i-t$ points the remaining number of classes equals
$w-9$ plus the remaining weight. The only possible losses are
the retained exceptions of removed classes. Thus, with $H$
an upper bound on these losses, the sum of charges of the
remaining classes must be at most
$$
                    (w-9)A_w-\binom w5+H.                 \tag{1}
$$
For $U\ge n-12$, take $n-12$ unassigned Hilton–Milner classes
and first consume all $k$ assignments of this type. This costs at most
$n-12+k<42$ exceptions, contradicting the
[twelve-point bound](ten-losses.md#theorem).
There are at most $W-k-3$ positive points left since $x$ is
untouched. The only padding issue is $W=16,k=0$ with thirteen
positive points, twelve of them units. Here $u\ge n-11$ by
total size, as checked in the replay. Take $n-11$ classes,
delete their ordinary centers together with one unit point and
pad by ordinary points to order twelve. The extra removed class
pays for the deleted unit, and $n-11<42$.

Once $U<n-12$, the original size and local tests in the replay
leave only $W\le11$, so at most eight points have positive weight.
For $m=11,10$ with $U+V\ge n-m$, take all $U$ and $n-m-U$
others, and consume all assignments. The losses are at most
$$
                    u+(m-4)(n-m-U+f).
$$
They must reach [85](losses-eleven.md#theorem) and 126,
respectively, the latter by complementary pairs.

### Counting long lists before deleting them

First take just $i$ unassigned Hilton–Milner classes,
$m=n-i$. Allow $b=i+k$ removed Hilton–Milner classes, including
all assigned companions. At $W=9,10$ use instead
$b=i+\min(i,k)$ since each selected class can bring along at
most one companion. In the two special cases above use zero
companions for $W=9,k=f=1$ and at most one for $W=10,k=3$.

Compute the slack in (1) with $H=b$ and the table charges of
the remaining classes. At $W=10,k=3,i>0$ subtract also
$$
        \min\left\{A_m-T_5(m)+1,\ 2\left(\binom{m-6}3+1\right)\right\}.
$$
Indeed if no companion went, one extra class and one fewer loss
give the first term. Otherwise the two surviving assigned
classes lose a point of their common block, giving the second.
Each long class uses at least $\delta_m$ of the remaining slack.
Keep the smallest bound so far on their total number.

Now also select $t$ unassigned classes of the four-point type.
At $W=9,10$ allow at most $y=\min(f,t)$ additional assigned
classes of this type, or $\min(f,2t)$ in the possible double
case. Allow $v=b+\min(k-b+i,\max(0,t-y))$ Hilton–Milner
classes in total. This uses the most favorable distribution
of the companions for a saving. At unit centers there are
at most $b-i+t$ in all and each four-point companion contributes
at least as much as a Hilton–Milner companion to both the
charge removed and the allowed losses. In the double case $k=0$.
At other weights take $y=f,\ v=i+k$.

Of the $t+y$ removed classes of the four-point type let $c$
be the largest number allowed to be long. Count $v+2(t+y-c)$
individual sites plus the extensions of $c$ four-sets.
Apply (1) again. At $w=12$ require at least 42 losses.
Even **ten individual sites and four four-sets** are impossible.
A perfect matching can hit the four four-sets and one individual
site. With no shared pair among these five prescriptions, any
$s$ have union size at least $4s-\binom s2\ge2s$, so use Hall.
Otherwise take a shared pair. There are at most three remaining
prescriptions, of size at least three after removing its endpoints
and ignoring those hit. A shared pair among them leaves at most
one more set with two available points. Without a shared pair
use Hall again. Complete the matching. Only nine losses can
remain, contradicting [ten on every matching](ten-losses.md#theorem).

## Replay

Run `leancap-run python3 -B paid_centers.py`.
The [checker](paid_centers.py) enumerates $j+d+a+u=n-9+W$.
It first requires enough total size. At $j\le3$ use
[the local exception test](sorted-link.md#local-exception-budgets)
with the [size table](link.md#keeping-the-number-of-exceptions-in-the-price-table)
separately for the $d,a$ groups. On $9+j$ points require
respectively 126, 126, 85 and 42 exceptions. For $j=0$ the
nine least center counts minus weights sum to at most zero,
since otherwise each of the remaining $n-9$ entries is positive.
The demand on these nine points totals at least 126 after
paying for full center stars. For $j=1,2,3$ the cited argument
applies with the improved eleven-point bound 85.

For the remaining counts enumerate $k,f$ as above, requiring
$U<n-12$. Test the short grounds and then (1) for all indicated
$i,t$. The entries count the first successful comparisons.

| $W$ | Eleven | Ten | Hilton–Milner charge | Four-point charge | Twelve | Prescribed matching |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 5747 | 198 | 872 | 515 | 0 | 0 |
| 9 | 13203 | 266 | 1261 | 50 | 36 | 0 |
| 10 | 6552 | 0 | 251 | 0 | 8 | 1 |
| 11 | 219 | 0 | 0 | 0 | 0 | 0 |
