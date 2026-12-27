# How many marked centers must supply large classes?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take maximal classes in a [minimum-mass first failure](heavy.md#theorem)
at rank five. Count distinct positive points as follows.

* $k$ center Hilton–Milner classes.
* Of these, $h$ center at least two such classes.
* A further $f$ center classes above triangle size whose exceptions
  share four points.

Then
$$
 2k+h+f\ \ge\ \begin{cases}
 8& W=9,\\
 13& W=10.
 \end{cases}
$$
In particular **one double and seven units require a unit
Hilton–Milner center**. With just one, at least five other
units center four-set classes, and all six others do if the
Hilton–Milner class is unique. With nine units and no such
Hilton–Milner center at least eight units center four-set classes.

**Ten units require at least two Hilton–Milner centers.**
With exactly two, both are repeated and at least seven further
units center four-set classes. Indeed $k+f\le10$ and $h\le k$,
so with two centers initially $h\ge1$. To exclude $h=1,f=8$
we give a separate check below.

## The charge at intermediate orders

Use the [mass test](mass-ten.md#the-first-count) with
$j,d,a,u$ classes and $U=u-k$, $V=a-f$. By
[the weight reduction](one-double.md#theorem) every assignment
is at a unit, so the counts agree with the two assignment stages.
We have $k\le4$ at mass nine and $k\le6$ at ten by the
same center bounds. As there $U<n-12$.
Use the original profile, the deletions to ten through twelve,
and the [room bound](mass-ten.md#how-many-classes-lose-a-point)
with $c$ small two-exception classes and no shrinkage credit.

First test whether some marked point has at least three
Hilton–Milner classes. This requires $h\ge1$. Among any
$i=2,\ldots,U$ unassigned classes chosen for deletion we
can insist on two at this point. Keep $m=n-i+1$ points
since their centers coincide. Allow at most $\min(i-1,k)$
companions and subtract $\binom{m-1}4$ from the room for
the extra missing class. For every profile under test with
$h\ge1$ some such choice has negative room.

Thus delete unassigned Hilton–Milner classes at ordinary
centers first, then at the $h$ repeated marks. For every
$i=0,\ldots,U$ we can use exactly $(i-U+h)_+$ companions
in the room bound at $m=n-i$. Pad only with ordinary points.
Bound the total extra charge units by the minimum over these
orders of the room divided by $\binom{m-8}2-1$, rounded down.
Call this bound $L$. Apply the
[sorted test](triple-units.md#charging-four-remaining-classes)
again with this budget.

## Spending the same bound at the final deletion

For $m=10,11,12$ with $t=n-m-U\le V$, erase all assignments,
all $U$ classes and $t$ unassigned four-set classes, deleting
the unassigned centers and padding as in
[deletion at any order](no-triple.md#a-deletion-at-any-order).
Among the $b=t+f$ four-set classes erased, at most
$q=\min(b,L)$ need their full trace charged. The others
have just two exceptions each. Thus charge $s=u+2(b-q)$
individual losses and $q$ four-sets. Use the bounds 126, 85,
42 at the respective orders, and the
[mixed matching test](mixed-lists.md#theorem) at twelve.
Taking fewer long lists can only strengthen these exclusions
by the first row of the table.

## The single projection

Run `leancap-run python3 -B marked_supply.py`. The
[checker](marked_supply.py) tests the strict reverse of each
inequality and the extra case at ten. Just one row remains,
$$
 (n,W,j,d,a,u,k,f,h,c)=(24,10,4,6,0,15,4,0,4,0).
$$
After all eleven unassigned deletions and four companions
the room at thirteen is two. Thus $L=0$ and the six large
non-Hilton–Milner classes have two exceptions each. Each
small class retains at least $\binom{12}4-82-2=411$ members,
above triangle size 405. By [projection](projection.md#theorem)
each has three exceptions on the original ground.

Replace all but one small class and all large classes by
full stars, leaving one intersecting class. The center counts
minus weights sum to $n-10$. The ten smallest entries sum to
at most zero, since either they are nonpositive or every
later entry is at least one. Each complementary pair on those
ten points therefore needs an exception, yet there are at
most $15+12+9=36<126$. This proves the bounds.
