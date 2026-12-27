# What remains on ordinary five-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 32 cannot be a first failure of the rank-five residue-four
formula. Take a [minimum-mass first failure](heavy.md#theorem).
After [pricing the support](five.md#single-demand-certificates)
and [removing four marks](four-marks.md#theorem) there are
22 profiles. At excess mass $d=W-z=0,1,2,3,4$ the support $z$
runs from five through $11,10,8,7,6$ respectively. Put
$m=32-z$ and $b=32-9+z+d$.

Run `leancap-run python3 -B thirtytwo.py`. The
[289 rows](thirtytwo.txt) have minimum margin $5556070$ at
scale $10^6$, for seven unit marks with 68 ordinary edges in
trace case 0. Three estimates use the ordinary restriction of
each class. We bound its size, count which classes disappear
from a cycle, and let each class choose between deleting points
and paying for pairs or individual members.

## The ordinary part of a class

Use the [order-33 prices](thirtythree.md#replay). Write
$O_{tk}, M_{tk}$ for stars of transversal pairs at ordinary and
marked centers respectively, with $t$ leaves of which $k$ are
marked. Write $D_k$ for a triangle with $k$ marks. Use $O_{00}$
for a class with no transversal pair. Enter a single pair
joining a mark to an ordinary point as $O_{11}$, and a single
pair between two marks as $M_{11}$.

A member of a class is forced if it contains a transversal pair
of that class. Let $R$ be the capacity minus the number forced.
Of these $R$ places, at most $U$ can serve ordinary sites,
where we use the following bounds.

| Class | $U$ |
|---|---:|
| Any $D_k$, and $M_{tk}$ with $k>0$ | $0$ |
| $M_{t0}$ | $\binom{m-t}{5-t}$ |
| $O_{5k}$ | $\mathbf 1_{k=0}$ |
| $O_{tk}$ with $t<5$ | $T_t(m+k)-L_{m+k}(t)$ |

A triangle has no unforced members. All exceptions missing a
center contain its leaves. For the last line apply
[the restriction theorem](retained-five.md#theorem) on the
ordinary points **together with the marked leaves**. Thus if
$Y$ is the maximum price for an unforced membership involving
a mark, the unforced part costs at most
$$
                  S\min(R,U)+Y(R-U)_+ .
$$
Here $Y=\max(Y_1+\sum w,Y_2,\ldots,Y_5)$ with the weights
for unforced payments at unit marks as at order 33.

## Hiding classes on a cycle

On ordinary points we need at least $m-8$ colors even on
the stable five-sets in an arbitrary cyclic order, by
Schrijver. Write $\sigma=b-(m-8)=2z+d-1$. Count the following
disjoint groups of classes. These are sufficient descriptions.
Other classes might disappear as well.

| Count | Classes | Condition on every ordinary member |
|---|---|---|
| $A$ | $M_{tk}$ with $k>0$, $D_2,D_3,O_{55}$ | None exist |
| $P$ | $M_{20},O_{54},D_1$ | Contains a fixed pair |
| $T$ | $M_{30},O_{44}$ | Contains a fixed triple |
| $Q$ | $M_{40}$ | Contains a fixed quadruple |

For $O_{44}$ every ordinary member contains the center and meets
each exception. The exceptions have the four marked leaves
and at least two distinct choices of last point. If an ordinary
member exists, any two such last points with the center give
the required triple. The other entries follow directly from
the pairs and the unique exception of each five-leaf star.

When the [cycle lemma](five.md#a-general-cycle-lemma) gives
`forest(0,q,t,p)`, we can hide any $p,t,q$ chosen classes from
these last three groups by putting two points of each trace
consecutively on a single cycle. Hence $A+p+t+q\le\sigma$.
At least one line of the following table holds.

| Trace case | Necessary bound within the case | Additional bounds |
|---|---|---|
| 0 | $A+P+T+Q\le\sigma$ | |
| 1 | $A+T+Q\le\sigma-2$ | |
| 2 | $A\le\sigma-4$ | $T\le3$, $Q=0$ |
| 3 | $A\le\sigma-5$ | $A+Q\le\sigma-4$ |
| 4 | $A\le\sigma-6$ | |

Indeed with $\ell=\sigma-A$ only $0\le\ell\le5$ needs
checking. Cap each count at six. If one line holds at the
capped counts it holds also at the original counts since the
thresholds on those counts are at most five. Otherwise
`forest_check` finds $\ell+1$ prescriptions the cycle lemma
can hide, a contradiction.

## Pricing deletion of ordinary points

The following applies to any cover of all ordinary five-sets.
Choose a cap $16\le B\le m$, a price $a$ per deleted point and
a price $r$ per selected pair. A class specifies points to
delete and pairs to retain. On **any** residual ground of at
most $B$ ordinary points avoiding its deletions it also pays
one per remaining member containing no selected pair of its
own. The sum of all the bills is at least
$$
 \min\left\{P_5(B,r),\
         \min_{0\le s\le B}\big(a(m-s)+P_5(s,r)\big)\right\},       \tag{1}
$$
where $P_5(s,r)$ is the [minimum of $I_5+rE$](five.md#single-demand-certificates)
over graphs on $s$ points. Indeed remove the union of the
specified points. If more than $B$ remain, keep any $B$.
Otherwise the point payments cover $a(m-s)$. On the remaining
points form a graph from all the specified pairs. Every
independent five-set costs at least one across the classes,
which proves (1). This graph is separate from the ordinary
graph of transversal pairs.

Put $c_t=\min(a,r,\binom{B-t}{5-t})$ for $t\ge2$. The following
upper prices for each class can be used simultaneously.

| Class | Price |
|---|---:|
| $M_{tk}$ with $k>0$, $D_2,D_3$ | 0 |
| $M_{t0}$ | $c_t$ |
| $D_1$ | $\min(a,r)$ |
| $D_0$ | $\min(2a,3r)$ |
| $O_{00}$ | $\min(5a,\binom{B-1}4)$ |
| $O_{5k}$ | $\min(a,(5-k)r)+\mathbf 1_{k=0}$ |
| $O_{tk}$ with $k>0,t<5$ | $\min(a,(5-k)r)$ |
| $O_{10}$ | $2a$ |
| $O_{t0}$ with $2\le t<5$ | $a+c_t$ |

For an obligatory $t$-set one can delete a point, select one
pair, or pay for all its extensions. For $O_{00}$ delete the
ordinary points of any fixed member, or use Erdős–Ko–Rado on
the retained ground, extending the ground by isolated points
up to $B$ if necessary. For $O_{5k}$ only the exception can
escape the pairs at its center. With any marked leaf, all
ordinary members contain the center and meet an exception
having at most $5-k$ ordinary points. Select its pairs with the
center or delete the center. With just one ordinary pair delete
both endpoints. With two to four ordinary leaves and no marked
leaves delete the center, then use the obligatory leaves.

## One ordinary edge on a four-set

In the [unit-mark calculation](thirtythree.md#zero-or-one-crossing-edge)
a four-set with no crossing neighbor and just one ordinary
edge still needs at least one unforced payment. The ordinary
graph is simple and a forced payment here must use that edge.
Let $Z$ count unforced payments on all four-sets of the $s$
points with no crossing to the unit mark, and $e$ the number
of ordinary edges on those points. Then
$$
     Z\ge\max\left(2I_4,\ 2\binom s4-\binom{s-2}2 e,\ 0\right).
$$
For $s\ge4$ this gives
$$
 Z+2ue \ge
 \max\left(2P_4(s,u),\
        \min\left(2\binom s4,\ \frac{2u}3\binom s2\right)\right).
$$
For the second term minimize over real $e\ge0$. The two
endpoints to check are zero and $2\binom s4/\binom{s-2}2$.
Use this improvement in [inequality (2)](thirtythree.md#an-edge-price-paid-out-of-high-degrees)
before adding the contribution from a single crossing neighbor.
It changes no other price. The direct enumeration of
[1,386 graph samples](check_nonforced.py) tests both versions.

## Six marks

Use [the earlier cases](thirtyfive.md#the-cases), with one
change when $z=6$ and $d\le1$. Case 2 means there is a marked
Hilton–Milner center. In case 3 there is none and at most one
split exception, **including** the possibility of no pure
exception. Cases 4 through 6 are unchanged.

In case 2 the [palette inclusions](repair.md#one-exception)
give equality of $P(B-i)$ for **all unit marks** $i$ in the
six-point support $B$. Indeed the marked center must be a unit
and its exception contains the other five marks. This excludes
pure classes as [before](thirtyfive.md#four-leaf-classes-with-six-marks).
It also excludes any $M_{tk}$ with $0<k<t$ whose center $y$
is a unit. Choose a unit $i$ different from $y$ and one chosen
marked leaf. The class serves $B-i$ but misses $B-y$, which
lacks every ordinary leaf. All centers are units at $d=0$, and
four-leaf centers must be units also at $d=1$ by
[one-trace repair](repair.md#exceptions-through-a-common-trace).
Likewise $D_2$ is impossible. Omit a unit vertex of the triangle
or a unit outside it to get different service on two such sites.

In every profile here, [at most two copies](thirtythree.md#repeated-pure-exceptions)
of a pure exception occur. Use the primary and secondary prices
of the earlier cases and charge a nonnegative price on primary
minus secondary copies of pure exceptions. In cases 4, 5, 6
there are at least $2,3,3$ primary pure copies and at least
$2,2,3$ split exceptions respectively. We can use these lower
bounds even when pricing all secondary copies as splits in
case 6. No nonpure exception repeats by
[simplicity](thirtyfour.md#which-colors-can-close-a-triangle).

## Replay

Each [row](thirtytwo.txt) starts with $z,d$, the exception case,
the trace case and the inclusive edge interval. Trace case 5
means no trace test. The [checker](thirtytwo.py) requires a
full partition of $0$ through $5b$ for case 5 or for **each**
of trace cases 0 through 4 at every prescribed $z,d$ and
exception case.

Use the [order-34 prices](thirtyfour.md#replay) through the
triangle prices, then the [pure discount](thirtythree.md#replay).
The next six nonnegative prices are the following.

* Primary minus secondary pure copies, primary pure copies and
  split copies. Add the corresponding charges to class bills
  and the lower bounds times their prices to the required bill.
* Discounts for the main trace bound, the triple bound in case 2
  and the joint inactive and quadruple bound in case 3. Subtract
  the respective upper limits times their prices from the
  required bill. In trace case 2 omit $M_{40}$.

Next come the count and pairs $(L,w)$ for the
[high-degree price](thirtythree.md#replay), the count and
quadruples $(2a,r,B,w)$ for deletion, and finally the
[ordinary graph triples](thirtyfour.md#replay). For each
deletion price add $w$ times (1) to the required bill and $w$
times the listed upper price to each class. Round down the
total added requirement and round up each added class bill.
The remaining graph and unit-layer prices use the same
inequalities as at 33 with the four-set improvement above.
Strict positivity of the required bill minus $b$ times the
largest class bill proves the result.
