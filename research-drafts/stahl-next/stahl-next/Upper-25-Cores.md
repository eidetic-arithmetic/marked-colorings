# Transversal counts on every shorter trace

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) at any order
$16\le n\le25$, take maximal intersecting classes and let $c(X)$
count those whose every member meets $X$. Then
$$
                   c(X)\ge |X|+e(X)-4
                   \qquad(0\le |X|\le5).
$$
In particular **at least 126 distinct four-sets** satisfy $c(X)=e(X)$
at every such order. Indeed the [rank-four third saving](Lower-Deficient.md#a-trace-count-in-every-order)
forces total shortfall at least 126 against $1+e(X)$ on four-sets.
Each four-set now contributes at most one. Equivalently the
$|X|$-set transversals, taken separately in each original color,
satisfy the lower-rank demands $|X|-4+e(X)$ simultaneously.

The [sixteen-point proof](Lower-Cores.md#opposite-sites-and-common-points)
bounds the number of large cores needed opposite a bad trace.
For more outside points the key is to **pay and delete the singleton
cores first**. The remaining large cores have to fit on a cycle of
this smaller ground. When that test fails, the other families must be
large enough to supply the missing centers for a second deletion.

## Counting the opposite cores

Use descending induction on $|X|$, starting with the required
five-set payments. The [weight bounds](five.md#theorems) give at
least five marked points, at most ten units of mass and at most one
double, all other positive weights being one. Thus sizes zero and
one are immediate. Write
$$
 Y=V\setminus X,\quad m=|Y|,\quad w=e(Y),\quad p=|X|+e(X)-c(X).
$$
Suppose $p\ge5$. Then $12\le m\le23$, $1\le w\le9$ and $5\le p\le9$,
as $X$ contains at least one mark and omits at least one.
There are $N=m-9+w+p$ nonempty restrictions to $Y$.

Count the intersections of the members of each nonempty restriction.
Write $z$ for the number of empty intersections, $s$ for the number
of singleton intersections and $T$ for the sorted multiset of sizes
of the remaining intersections, called cores below. Each $y\in Y$
is in $c(X+y)-c(X)\ge p-3+e_y$ intersections, giving
$$
                  s+\sum_{t\in T}t\ge m(p-3)+w .
$$
At $p=5$ we have $z\ge1$. Otherwise replace each restriction by a
star at any point of its intersection. The center counts minus
weights sum to $m-4$ and their five smallest entries sum to at least
one. The fifth is at least one, and every entry from the fifth on must
equal one. Yet assigning at a fixed $y$ whenever possible makes its
entry at least two.

Put $A_m=\binom{m-1}4$, $H_m=A_m-\binom{m-6}4+1$ and
$R_m(T)=\sum_{t\in T}\binom{m-t}{5-t}$. We need
$$
 zH_m+s\left(A_m-\binom{m-5}4\right)+R_m(T)
                   \ \ge\ \binom m5+wA_m .                    \tag{1}
$$
Use Hilton–Milner at an empty intersection. At a singleton $y$,
some original member misses $y$ since [the classes are nonstars](Star-Quotient.md#no-proper-balanced-part-of-a-first-failure).
It meets $Y$ in at most four points, forbidding at least
$\binom{m-5}4$ extensions at $y$.

The [integer replay](upper25_cores.py) enumerates $z+s+|T|=N$
using these two inequalities. Only $p=5$ survives. In all 14,940
rows, the five largest cores dominate one of
$$
 (4,4,4,4,4),\quad (2,4,5,5,5),\quad
 (3,4,4,4,5),\quad (3,3,4,5,5)
$$
componentwise. Reserve these five names. On any twelve points
their lists alone are impossible as losses in a one-name saving
by the [five-core matching test](Lower-Cores.md#reducing-to-twelve-points).
Indeed five four-sets cost at most 40 sites, and otherwise two
matching edges in the first two cores, possibly equal, leave at most
nine retained sites.

## The first deletion

For any $m-12+w$ available assignments to centers, we can erase
names down to twelve points as follows. Pay assignments with units
of weight at their centers until no more such payments are possible.
Take $m-12$ further assignments, delete their centers and pad to
$m-12$ deleted points of residual weight zero. Padding is possible
since the weight is at most nine. Drop the paid and selected names,
leaving $7+w'$ names for residual weight $w'$. The only possible
losses are members missing their chosen centers. This is the
[paid deletion rule](deletion-prices.md#proof) with five extra
names, precisely the five reserved ones.

If $z\le3$, the nonempty intersections apart from the reserved five
already provide that many assignments at zero cost. Drop the reserved
five as well. This contradicts [ten losses on every matching](ten-losses.md#theorem).
Suppose $z\ge4$. First use only the $s$ singletons. If there are
$m-12$ unreserved assignments after paying, the same contradiction
applies. Otherwise erase **all** the singletons by this rule, deleting
one point per unpaid singleton, with padding. If the remaining weight
is $a$, the remaining order is
$$
           l=m-s+w-a=z+|T|+4-a>12.
$$
No payment is lost. We keep $z+|T|$ names, including any whose
restriction has become empty.

Two tests apply here.

1. If $5+a$ of the cores in $T$ can all be made unstable on a
   cycle, at most $l-9$ names serve its stable sites, contradicting
   Schrijver. Use the [linear forest schedule](five.md#a-general-cycle-lemma)
   on the $5+a$ largest cores when available. A vanished class
   imposes no condition and may be given a dummy core of the same
   size.
2. Each of the $z$ other restrictions is contained in a maximal
   nonstar on these $l$ points by the
   [nonstar completion argument](retained-five.md#a-restriction-bound-in-every-rank).
   Thus
   $$
                 B=zH_l+R_l(T)-\binom l5-a A_l\ge0 .
   $$
   After enlargement $B$ bounds the sum of the shortfalls of
   these $z$ classes from $H_l$.

## The second deletion

Here are all 16 surviving rows grouped by order and weight.
Run `python3 -B upper25_cores.py` for the individual core sizes and
the comparisons.

| $l$ | $a$ | $z$ | Rows | Largest $B$ |
|---:|---:|---:|---:|---:|
| 13 | 2 | 5 | 4 | 78 |
| 13 | 3 | 6 | 2 | 8 |
| 14 | 2 | 6 | 1 | 450 |
| 15 | 3 | 7 | 4 | 198 |
| 15 | 4 | 8 | 2 | 18 |
| 16 | 3 | 8 | 1 | 792 |
| 17 | 4 | 9 | 1 | 49 |
| 18 | 4 | 10 | 1 | 780 |

Use all $|T|-5$ nonreserved cores as zero-cost assignments. We
need just $k=z-3$ assignments among the $z$ completions, since
$|T|-5+k=l-12+a$. Use the same paid deletion rule and drop the
reserved five. For $l\ge14$ those five cores all have size five
and cost at most five incidences together.

Write $K_l=3\binom{l-3}3+\binom{l-3}2$ for triangle size. In every
row except $l=14$, $B<4(H_l-K_l)$, so at least $k$ completions
exceed triangle size.

* At thirteen each of those $k$ classes has [at most nine
  exceptions](large-thirteen.md#the-cost-of-each-group-of-exceptions).
  Their costs plus $R_{12}$ of the five reserved cores total at most
  39, less than the required 42.
* At fourteen at least two exceed 550 since $5(646-550)>450$.
  A third reaches 517 since $4(646-516)>450$. The first two have
  [at most ten exceptions each](fourteen-centers.md#four-large-classes-on-one-matching).
  For the third use a [pair or a triple with at most two outliers](wide-fourteen.md#theorem).
  The pair case has no outliers. Thus the costs are a pair and
  at most 25 sites or a triple and at most 27 sites, inside the
  [mixed bounds](mixed-lists.md#theorem) of 26 and 33.
* At fifteen, seventeen and eighteen the [non-Hilton–Milner cap](five.md#normalization-and-capacities)
  $T_4(l)=A_l-2\binom{l-6}4+\binom{l-7}4+2$ implies at least $k$
  Hilton–Milner classes, except that at eighteen we may need one
  further class above triangle size. Indeed $B<4(H_l-T_4(l))$
  in the first two orders and $B<5(H_l-T_4(l))$ in the last.
  The [exception bound](heavy.md#two-four-sets-suffice-above-triangle-size)
  there is $l-4$. Even $5+k+l-5$ incidences are fewer than 42.
* At sixteen all five chosen completions have at most four
  exceptions or [a common four-set apart from one outlier](projection.md#longer-lists).
  With $q$ of the latter lists use $q$ four-sets and at most
  $5+4(5-q)+q$ individual sites. These fit the
  [mixed bounds](mixed-lists.md#theorem) for every $0\le q\le5$.

Thus every row contradicts the twelve-point loss theorem. This
finishes the induction.
