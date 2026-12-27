# At most eight mark units on fourteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

At order fourteen a minimum-mass [first failure](five.md#theorems)
for five-sets with demand $1+e(S)$ must have one of the following
weight profiles.

| Points of weight two | Points of weight one |
|---:|---|
| 0 | 5, 6, 7, 8 |
| 1 | 4, 5, 6 |

Thus **at most one point can carry a double mark and the entire
mass is at most eight**. By the [triple-mark exclusion](retained-fourteen.md#result)
it suffices to consider $d$ doubles and $i$ unit marks, $z=d+i\ge5$,
$W=2d+i\le16$. Run `python3 -B few_units.py` after the matching
and thirteen-point checks in that proof.

## Counting centers

Use maximal nonstars. Keep the distinction between large classes
of size above 550 and the $j$ small classes. All pairs of points
have total weight at most four. By the [six-list bound](six-centers.md#a-triple-mark-at-fourteen),
there can be at most one surplus center $v$, then with exactly
$1+e_v$ large classes. Indeed if a point has surplus at least two
it can be paired with an ordinary point. Ordinary points exist
whenever $z<14$. For $z=14$ the group bound still gives $j\ge4$,
and the charge $4\cdot165+15\cdot69>1573$ already excludes this
case. Here 1573 is the available excess of $715(5+W)$ over
$2002+715W$.

Count three kinds of large classes at each point.

* A Hilton–Milner class costs at least 69. Its center is ordinary
  or has a weight reached by at least six points, by
  [one-exception repair](repair.md#one-exception).
* Other large classes cost at least 103.
* For the latter at a double mark with $d<3$ use 123 instead.
  They have no common quadruple of exceptions, since at most one
  further point can tie the double and in that case some leaf has
  smaller weight. Use [repair of the last survivor](repair.md#exceptions-through-a-common-trace)
  and the [exception table](fourteen-centers.md#the-weight-four-calculation).

The [enumeration](few_units.py) chooses the weight of the surplus
point, if any, then a multiset of class counts within each remaining
weight. Keep total charge at most 1573, counting 165 per small
class. Outside the stated profiles this gives 167 rows.
Subtracting all these lower charges from 1573 gives the slack.

## When a surplus is available

Remove the surplus point and its $1+e_v$ large classes. Charge
one exception for each removed Hilton–Milner class and ten
for each other removed class. As in the
[restriction argument](retained-fourteen.md#a-surplus-away-from-the-triple-mark),
add this cost to 693 and subtract 34, 53 and 63 for the three
kinds of surviving large classes respectively. The result $B$
is an upper bound on the total charge $L'=495-|F'|$ of the
$j$ restricted small classes. Requiring $B\ge86j$ removes 99 rows.

At most $j-4$ of the small classes can cost less than 90. Indeed
at their maximum-degree points on the restriction they have
[at most three exceptions](retained-fourteen.md#what-a-restriction-to-thirteen-can-retain).
Assign these classes to those points alongside the remaining large
classes. No point $y$ can now have more than its weight assigned.
Otherwise delete $v,y$ and use the $1+e_v$ removed classes with
$1+e_y$ assigned classes at $y$. All six or fewer lists are
admissible on the remaining twelve points, contradicting the
[matching bound](six-centers.md#a-matching-lemma). The unused
mark units before the new assignments number $j-4$.

For a small class with $L'\le111$, complete on the restriction and
choose a maximum-degree point $y$. Just as in the
[second restriction](retained-fourteen.md#a-surplus-away-from-the-triple-mark)
this point must have fewer original large classes than its weight
or satisfy $e_y+e_v>2$. Otherwise the three-list test with a
possible prescribed pair applies. If no point qualifies, put
$t=0$. If there is just one such point, the classes under
consideration each have at most 121 sites avoiding both points.
At least $792-50=742$ memberships on that ground are needed from
the small classes because all the other centers are filled to their
weights. An upper bound on the number of these classes is therefore
$$
              t=\min\left(j,\left\lfloor(330j-742)/209\right\rfloor\right).
$$
In either case
$$
              B\ge112j-22t-4\min(t,j-4).
$$
The last inequality removes a further 52 rows. Skip it when more
than one point qualifies.

## Six-point blocks of unit centers

Suppose $d\le1$ and $8\le z\le10$. Choose one Hilton–Milner
class at each of the $m$ distinct unit centers of such classes.
At a chosen center $a$ write $E_a$ for its exception and
$D_a=E_a+a$ for its six marked points.

**Every chosen center $b$ in $E_a$ has $D_b=D_a$.** If
$E_a,E_b$ meet, the class at $b$ pays $E_a$ and hence
$E_a-b+a$ by [equal-weight repair](repair.md#one-exception).
This last site misses $b$, so must be $E_b$. If the exceptions
are disjoint they exhaust ten marks and $a\in E_b$. Choose a
unit mark $c\in E_a-b$. The class at $b$ pays $E_a-c+a$ but
misses $E_a$, contradicting the same palette equality.

Group the chosen centers by their blocks. Each group contains at
least $m-(z-6)$ chosen centers and groups are disjoint. Hence
$$
                     m\le\max(6,2(z-6)).
$$
This excludes nine further rows.

## Seven final rows

Either $j=5$ and every point centers exactly its weight in large
classes, or $j=4$ and there is a marked surplus point $v$ with
every other point filled to its weight. Replace the large classes
by stars. For $j=4$ delete $v$. We need ordinary coverage by $j$
small classes on $9+j$ points up to the large-class exceptions.
When $z=6$ each Hilton–Milner exception contains all the other
marks. Those centered away from $v$ disappear, and the ones at
$v$ leave at most one distinct site.

Run the [cycle test](retained-fourteen.md#a-cycle-for-the-remaining-classes)
with the same charge allowances. The following counts use the
slack above the lower charges just defined.

| $d$ | $i$ | $j$ | Slack | Forest schedules | Random cycle |
|---:|---:|---:|---:|---:|---:|
| 0 | 9 | 5 | 25 | 3 | 0 |
| 1 | 7 | 4 | 27 | 9 | 1 |
| 2 | 3 | 4 | 9 | 1 | 0 |
| 2 | 4 | 4 | 8 | 1 | 0 |
| 2 | 4 | 4 | 42 | 46 | 0 |
| 2 | 4 | 4 | 22 | 5 | 0 |
| 6 | 0 | 4 | 16 | 1 | 0 |

The one unscheduled combination has at most fourteen sites on
thirteen points, so $14\cdot91<1287$ supplies an intact cycle.
All seven cases contradict Schrijver's theorem.
