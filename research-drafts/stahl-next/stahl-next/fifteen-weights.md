# A largest mark of at most three at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) at fifteen,
each point has weight at most three. It therefore suffices to test
$$
                      \chi_{16}(KG(15,5))=52.
$$
Use the [link price](link.md#theorem) giving a cap of five and
the [four-mark theorem](four-marks.md#theorem) requiring at least
five marked points. We exclude $h=4,5$ at $x$. Let $q=W-h$
be the mass off $x$, so $4\le q\le16-h$. Use maximal nonstar
classes throughout. The charge per class is $1001-|F|$ and the
total budget is 3003.

Call a class of size above 726 large. At a maximum-degree center
its exception list is [admissible](projection.md#longer-lists)
on any twelve points. In particular it has at most $m-3$ entries
on $m\ge10$ points, allowing one extra beyond the extensions of
a fixed four-set. Count the classes as follows.

* $j$ small classes cost at least 275 each.
* $p$ large classes are centered at $x$.
* The other large classes number $r+u$ with $u$ Hilton–Milner
  and $r$ others. Each Hilton–Milner class costs 125. None is
  centered at $x$ by [one-exception repair](repair.md#one-exception).

## Three centers

**Any group of at least three points of weight at most one
centers at most two classes above its total weight**, counting
large classes only. Otherwise choose three points with the
largest counts minus weights. Their sum is at least three, since
either the third entry is positive or removing the remaining
entries cannot lower the sum. Delete the three points and a
number of classes centered there equal to three plus their
combined weight. The latter is at most six classes. Their
[admissible lists](six-centers.md#a-matching-lemma) on twelve
points together retain at most five entries on some matching,
contradicting [six losses](six-losses.md#theorem). In particular,
ordinary centers account for at most two large classes.

Run `python3 -B fifteen_weights.py` using the
[projection checks](projection.md#theorem). These are the counts
in [the checker](fifteen_weights.py).

| $h$ | $q$ | Link tests leave | After loss bounds | After three centers |
|---:|---:|---:|---:|---:|
| 5 | 5 | 6 | 4 | 0 |
| 4 | 4 | 43 | 37 | 6 |
| 4 | 5 | 81 | 63 | 14 |
| 4 | 6 | 29 | 21 | 1 |
| 4 | 7 | 4 | 2 | 0 |

For the first column of counts use the
[link tests](link.md#budgets-before-restriction) with $h$ at $x$
in place of six, so the demand on its link is $(h+1)1001+286q$.
Allow all large classes there except a common quadruple when
$q<2h+2$. Indeed [repair of the last survivor](repair.md#exceptions-through-a-common-trace)
would require two other points of weight $h$ or all four leaves
and another point at that weight. There are at least four other
marks. With at most five marks all Hilton–Milner centers must
be ordinary. For $q>4$ the test simply allows up to $q+2$ such
classes when $q\le10$ and imposes no count for larger $q$.

For the second count use the
[sorted-center test](fourteen-centers.md#the-weight-four-calculation)
after replacing the large classes by stars. Write $E$ for the
upper bound on total exceptions from the link test. For $j\le1$
one needs $u+7(p+r)\ge126$ on ten points, and for $j=2$ one
needs $u+8(p+r)\ge70$ on eleven. The latter estimate below 70
also gives the intact complementary pair needed to reach eleven.
For $j=3$ require $E\ge42$, using the
[unmarked matching bound](hexagon.md#theorem). For $j=4$
require $E\ge19$, using [cycles on thirteen](paired-cycles.md#theorem)
or the twelve- and eleven-point lower bounds on smaller grounds.

**All marks away from $x$ are now units.** For $q=4$ this follows
from support. At $q=5,6,7$ respectively the surviving rows have
$u\ge3,6,9$. A marked Hilton–Milner center requires at least
six marks at least as heavy, so these centers must have weight
one given $q\le7$. At most two are ordinary. At $q=5$ use
support six, and at $q=7$ use the three-center rule on all points
of weight zero or one.

At $q=6$ a nonunit would leave exactly four unit marks and one
double off $x$. Thus $u=6$, and the rows give $r\ge3$. Every
one of these $r$ classes must be centered at the double since
the Hilton–Milner classes exhaust the allowance elsewhere off
$x$. Take two ordinary or unit points with combined surplus
at least two, possible by the same sorted argument. Delete them
and the double. Delete three large classes at the double and
two plus the combined weight in Hilton–Milner classes at the
other two points. Three admissible lists and at most four
individual losses fit [one matching](six-centers.md#a-matching-lemma),
again impossible.

The three-center rule now gives $r+u\le q+2$. This gives the
last column of counts. Only $h=4$ remains.

## Charges after deletion

For each point off $x$ take the positive part of its large-class
count minus its weight. Their sum $s$ is at most two by the same
rule, padding with ordinary points if necessary. It is at least
$r+u-q$ and at least $u$ when $q=4$. These bounds give $s=1$ or
2 in the last 21 rows. Delete the surplus points, padding with
ordinary points to delete exactly $s$, and all the large classes
centered there. Exactly $s$ more classes than the removed weight
are deleted.

On the remaining ground of size $m$, charge $\binom{m-1}4$
minus retained size. Here are lower bounds for classes whose
centers survive, with the last column applying to any small class.

| $m$ | Hilton–Milner | Several exceptions | Several without a common quadruple | Small |
|---:|---:|---:|---:|---:|
| 13 | 34 | 53 | 63 | 85 |
| 14 | 69 | 103 | 123 | 163 |

The last column is [the projection theorem](projection.md#theorem).
For the others the conditions are on the original exceptions.
The [thirteen-point argument](retained-fourteen.md#what-a-restriction-to-thirteen-can-retain)
still applies when two points were deleted. An exception losing
two points forbids at least 126 four-sets. If all exceptions
survive, use the small lists on [thirteen](large-thirteen.md#the-cost-of-each-group-of-exceptions)
or [fourteen](fourteen-centers.md#the-weight-four-calculation).
When the restriction exceeds triangle size the retained center
is still a maximum-degree point. Its degree is at least the
size minus eleven, while any other degree is at most
$\binom{m-2}3+11$. The members through the center meeting all
exceptions are forced by original maximality. On fourteen an
exception using the deleted point forbids 126 four-sets. Without
a common quadruple either a second lost exception or a surviving
exception forbids at least 35 more. There are at most eleven
exceptions in all. These comparisons give the table.

There are 25 comparisons including both possibilities for $s$.
The following are the exits in `restrict`.

* For $s=1,j=5$ the only row has $(q,p,r,u)=(5,4,0,6)$.
  Deleting at most two Hilton–Milner classes leaves at most
  $1573+2-4\cdot123-4\cdot69=807$ for five small classes at
  fourteen, impossible.
* For $s=2$, except $j=3,q=5$, try the numbers $a,b$ of
  deleted non-Hilton–Milner and Hilton–Milner classes.
  Use $2\le a+b\le4$, with $b=u$ and $a+b\le4-u$ if $q=4$.
  Indeed then all Hilton–Milner centers are ordinary, and there
  are exactly two positive surplus units. At most $10a+b$ losses
  are possible on thirteen. Thus the budget for the small classes is
  $$
              B=693+10a+b-63p-53(r-a)-34(u-b).
  $$
  Among sixteen comparisons $B\ge85j$ requires $q=5$, $j=p=4$,
  $r+u=q+2$ and $r\le2$. Each of the four charges is at most
  $B-3\cdot85\le106$.
* Six comparisons need a further matching, and two need a cycle.
  These are treated below.

In the surviving thirteen-point comparison every point except
$x$ has its weight in large classes. Assign a small class by
[the thirteen-point table](wide-thirteen.md#theorem) on the
restriction. If it can use a center other than $x$, delete that
center, its large class if any, and this small class. The latter
costs at most a pair and two extra sites. Across both steps at
most five large lists were deleted, at most two non-Hilton–Milner.
Group the singleton lists in groups of at most four. There are
at most three admissible lists in total. They fit with one
prescribed pair and two arbitrary sites. Consequently all four
small classes must be centered at $x$, ruling out the triangle
alternative since it would permit another center. Each has at
most 37 members off $x$. The four classes and all large exceptions
together cover at most $4\cdot37+E<792$ sites on the twelve
points off $x$ and the first two deleted points. Replacing the
large classes by stars still requires ordinary demand there.

## Final matchings and cycles

Here $q=5$. Every marked Hilton–Milner exception contains $x$
since the other five marked points must form that exception.
For each class in the $p$ and $r$ groups try the following
allowances from the [size and exception table](link.md#keeping-the-number-of-exceptions-in-the-price-table).
An entry gives charge, individual sites, quadruples. A quadruple
stands for distinct extensions.

| Center | Allowances |
|---|---|
| $x$ | $(215,2,0),(235,3,0),(255,4,0),(255,1,1)$ |
| Other | $(180,2,0),(200,4,0),(200,0,1),(255,1,1)$ |

Keep the total charge at most $3003-275j-125u$. Write $l,k$
for the sums of the individual sites and quadruples. The
[checker](fifteen_weights.py) runs 368 comparisons.

* $j=3,p=6,r=0$. Delete $x$, a surplus point off it, and an
  ordinary point. Remove all six at $x$ and one plus the weight
  at the chosen surplus point. At most one singleton survives
  from these latter classes. Use the [mixed bounds](no-surplus.md#mixed-prescriptions-on-twelve-points)
  for $k$ quadruples with $l+1$ sites.
* $j=3,p=5,r+u=7$. Delete $x$ and the two points accounting for
  $s=2$. Replace all large classes by stars. Every mark is paid
  and the three remaining classes face ordinary demand on twelve
  points. There are at most two surviving ordinary Hilton–Milner
  losses. Hit $i=\min(k,4)$ quadruples and count
  $l+2+8(k-i)$ individual sites. This number times six is at
  most ten times the mixed bound for $i$ quadruples. The same
  frequency calculation gives expectation strictly below **ten**,
  contradicting [the unmarked bound](hexagon.md#theorem).
* $j=4,p=5,s=1$. Delete $x$ and the one surplus point off it.
  Again the large centers pay all marks on the remainder since
  $r+u=q+1$. At most one ordinary Hilton–Milner loss survives.
  The four remaining colors face ordinary demand on thirteen
  points. For $l+1+9k\le18$ use the [paired cycle](paired-cycles.md#theorem).
  For just one quadruple and $l+1\le15$ prescribe a triple
  inside the quadruple instead. The checker also allows the
  [linear forest schedule](five.md#a-general-cycle-lemma).
  The stable sites require five colors.

This completes the exclusion of weights four and five.
