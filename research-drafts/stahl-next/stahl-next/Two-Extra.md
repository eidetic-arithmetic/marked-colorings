# Two colors beyond the prescribed weight

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On five-sets of $n\ge10$ points, give every point a nonnegative
integer weight. Put $W$ for their sum and $e(S)$ for the weight
on $S$. With $W+2$ intersecting families the minimum total
shortfall against $1+e(S)$ is
$$
 \begin{cases}
  0 & n=10,\\
  100 & n=11,\\
  \binom{n-2}5 & n\ge12 .
 \end{cases}
$$
Shortfalls count memberships with multiplicity. In particular
the **second saving at twelve costs 252**, and the third at
thirteen costs 462. The statement applies unchanged to the
saving of $n-10$ names at fold $5q-4$ with arbitrary extra
weights, by adding $q-1$ at every point.

At ten use complementary pairs, and at eleven apply the
[sharp marked result](Eleven-Sharp.md#theorem). For $n\ge12$
use the prescribed stars and stars at two distinct points.
For zero weights this is optimal by
[opposite shifts](Opposite-Shifts.md#theorem) at twelve and
thirteen. From fourteen it follows from Frankl and Füredi's
[two-family theorem, stated as Theorem 2 by Ellis and Lifshitz](https://arxiv.org/html/1610.03027v4),
since $n>(3+\sqrt5)5/2$.

## The available exceptions

Suppose there is a strict improvement at $n\ge12$. Write
$$
  D_0=\binom{n-2}5,\qquad A=\binom{n-1}4,\qquad
  L(F)=A-|F|,\quad g(F)=|F|-\Delta(F).
$$
Minimize $W$, which is positive. No family lies in a star.
Otherwise consume one unit at its center if possible, or
restrict off the center. In the latter case $W+1$ families
there leave at least $\binom{n-1}5-\binom{n-2}4=D_0$
losses by Erdős–Ko–Rado. Summing the demand shows
$$
               \sum_F L(F)\le2A-\binom n5+D_0-1
                            =\binom{n-2}3-1.                  \tag{1}
$$
Each of at least three families costs $\binom{n-6}4-1$ or
more by Hilton–Milner. This exceeds the budget in total for
$n\ge15$. Indeed $3\cdot125>286$ at fifteen and the ratio of
$\binom{n-6}4-1$ to $\binom{n-2}3$ increases thereafter.

Call a family large in diversity if $g\ge9$. Write $j$ for
the number of these families and $R$ for the total diversity
of the others. The table gives the minimum charge bounds and
maximum possible $R$ from (1). A dash excludes the count.

| $n$ | Charges for $g=1,\ldots,8$ | Charge for $g\ge9$ | $R$ at $j=0$ | $j=1$ | $j=2$ |
|---:|---|---:|---:|---:|---:|
| 12 | 14, 23, 28, 30, 30, 29, 28, 37 | 42 | 28 | 16 | 7 |
| 13 | 34, 53, 62, 65, 65, 64, 63, 62 | 81 | 17 | 8 | 0 |
| 14 | 69, 103, 117, 121, 121, 120, 119, 118 | 117 | 9 | 1 | – |

Three large diversities are impossible throughout. As in the
[twelve-point diversity calculation](twelve.md#how-many-exceptions-can-be-afforded),
use Kupavskii–Zakharov at $u=3$ for $g\ge\binom{n-4}2$,
giving charge at least $\binom{n-4}4-\binom{n-4}2$.
For smaller $g$ use $K(g,n-6,4)-g$, by taking complements
of the exceptions off a maximum-degree point and their
four-shadow. Run `python3 -B two_extra.py`. The
[checker](two_extra.py) subtracts the large charges and
maximizes total small diversity by trying each possible last
summand within every smaller budget.

## What a surplus center costs

Assign each small-diversity family a maximum-degree center.
Write $a_x$ for the number assigned to $x$ minus its weight,
so $\sum a_x=2-j$. Let $R_x$ sum the diversities assigned at
$x$. Restrict away from $x$. A family assigned there serves
at most its diversity. For a large-diversity family $F_i$
write $L'_i(x)$ for its shortfall from $\binom{n-2}4$ on
this restriction. By counting demand and applying Erdős–Ko–Rado
to the other families, the losses **off $x$** satisfy
$$
        D_{\bar x}\ge D_0+(a_x-1)\binom{n-2}4
                          +\sum_{i=1}^j L'_i(x)-R_x .           \tag{2}
$$
In particular $a_x\le1$.

Each $L'_i(x)$ is at least 14. For $n=13,14$, a smaller
shortfall forces the restriction into a star at $y$ by
Hilton–Milner. Any member through $x$ missing $y$ forbids
$\binom{n-6}4>13$ sites of that star, impossible. For $n=12$
a smaller shortfall leaves at least 197 members on eleven
points, hence diversity at most seven by the
[eleven-point bound](losses-eleven.md#replacing-small-diversities).
At a maximum-degree point $y$ of the restriction at most
$210-197+7=20$ star sites are missing. Two members through
$x$ avoiding $y$ would forbid at least $K(2,6,4)=24$
of them. Thus at most one additional exception can occur,
leaving at most eight in total at $y$, a contradiction.

## No large diversity

When $j=0$, replace all families by their assigned stars at
an expense of at most $R$ losses. Their loss is
$\sum_S(1-a(S))_+$. There must be just two positive entries.
Indeed if there are at least three, transfer units from a
positive to a negative until there are three ones and a single
minus one. This weakly decreases the sum by convexity, pairing
sites that exchange the two points. The final sum is
$$
 \binom{n-3}5+\binom{n-4}4+3\binom{n-4}3
           =D_0+2\binom{n-4}3>D_0+R.
$$
So there are two ones, forming a pair $P$, and all other
entries vanish.

Count only on the sites containing at most one point in $P$.
The stars leave $D_0$ losses here and make no excess payments.
On these sites each original family has at most as many members
as its assigned star. To see this take its center $x$ and
$g\le8$ exceptions.

* If $x\in P$ and some exception contains the other point
  of $P$, it forbids at least $\binom{n-6}4\ge15$ counted
  sites through $x$. Otherwise complements of all exceptions
  outside $P$ forbid at least $K(g,n-7,4)\ge g$ such sites.
* If $x\notin P$ and an exception contains both points of $P$,
  again it forbids at least 15 counted sites. With just one
  point of $P$ in an exception, every disjoint extension of
  $x$ is still counted, giving the same bound. Otherwise use
  complements outside $P\cup\{x\}$ to forbid at least
  $K(g,n-8,4)\ge g$.

The shadow comparisons are also in [the checker](two_extra.py).
Thus the original loss is at least $D_0$.

## One large diversity

There is a surplus center $x$ with $a_x=1$. By (2) we need
$R_x\ge15$, so $n=12$, $R\le16$, and this is the only
surplus. All other entries vanish. Write $F$ for the one
large-diversity family. Its restriction off $x$ has size
$f\ge195$ by (2) and at most 196 as proved above.

Choose an exception $E$ in a family assigned to $x$.
Put $H=[12]\setminus(E\cup\{x\})$. All 15 sites $x+B$,
$B\in\binom H4$, are missing in this family. Through $x$
the assigned stars would meet demand exactly. By (2) at
least $266-R_x$ losses occur off $x$, leaving at most
$R_x-15$ through $x$. Families assigned elsewhere can add
at most $R-R_x$ exceptions to the star count. Thus $F$
contains at least $15-(R-15)\ge14$ of these sites.

Every member of $F$ off $x$ must therefore use at least three
points of $H$, apart from sets meeting $H$ in one fixed pair,
the complement in $H$ of the possibly absent $B$. There are
at most $\binom53=10$ exceptions to this three-point rule.
Among sets obeying it the largest possible degree is at a
point of $H$ and is
$\binom52^2+\binom53\binom51+\binom54=155$.
Thus the restriction has diversity at least $195-165=30$.
The [triangle bound](losses-eleven.md#a-class-close-to-a-triangle)
at size 195 or 196 puts the restriction in a triangle, missing
at most one of its 196 members.

Every site of $F$ through $x$ must also use two of those
three triangle points. Otherwise its complementary seven
points contain at least two triangle points, hence at least
$\binom53=10$ members of the full triangle. This would give a
disjoint pair. Yet at most 12 of the 15 four-sets on $H$
contain two points of any fixed triple, a contradiction.

## Undoing the shifts at twelve

If intersecting families $F,G$ on twelve points have union of
size at least 534, **each has diversity at most two**.

First observe that if one has a point $y$ with at most two
exceptions, the other has at least $534-330-2=202$ members
off $y$. By the [eleven-point charges](Eleven-Structure.md#replacing-the-small-classes)
these have diversity at most two, with a center $x\ne y$
in at least 200 members. Any further member through $y$
missing $x$ would forbid 15 of the 210 star sites there,
when at most ten are missing. Hence the entire other family
has at most two exceptions at $x$.

Perform [opposite shifts](Opposite-Shifts.md#opposite-shifts)
to termination. The union stays at least 534. In the
[completed pair](Opposite-Shifts.md#finite-check) at least
one family is a star since otherwise the union is at most
532. Thus before completion the two shifted families have
centers with at most two exceptions apiece by the observation.
The centers are distinct.

Undo a shift. If one of the two centers is outside the
transposition its degree is unchanged. Apply the observation
again, since the union before the shift is still at least
534. Otherwise the transposition exchanges the two centers
$x,y$. In the family centered at $x$, at least 200 members
use $x$ but not $y$, by the same count off $y$. At most two
avoid both. The total using exactly one center and the number
avoiding both are unchanged by the shift.

Before the shift, remove $x,y$ from members using just one
of them to get two cross-intersecting families of four-sets
on ten points. Their total size is at most 210 by regularity
of the disjointness graph, comparing one family with the
neighbors it forbids in the other copy. If the smaller has
size $1\le g\le105$, its forbidden neighborhood has size at
least $K(g,6,4)\ge g+14$ by the
[shadow check](two_extra.py). This leaves total size at most
196. Therefore one side is empty, so one center has at most
the two exceptions avoiding both. Apply the observation to
the other family. Continuing back proves the stability claim.

## Two large diversities

With $j=2$ the small diversities sum to at most seven at
twelve, and to zero at thirteen. No positive $a_x$ is
possible by (2). All entries thus vanish. Replace all small
classes by stars, leaving the two other families to cover
all sites with at most $D_0-1+R$ losses. At thirteen this
contradicts the [two-color bound](Opposite-Shifts.md#theorem).
At twelve their union is at least $792-251-7=534$, contradicting
stability. This exhausts (1) and proves the theorem.

## Replay

The [four eleven-point checks](Eleven-Sharp.md#checking-the-lower-bounds)
include the lifted pair and the triangle table at sizes 195
and 196 used here. In addition run `python3 -B two_extra.py`
for (1), the small-diversity sums and the inverse shift.
