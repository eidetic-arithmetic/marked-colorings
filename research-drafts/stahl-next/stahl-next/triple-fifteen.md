# No triple mark at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) at fifteen
points the largest mark is at most **two**. The sufficient test
at fifteen thus becomes
$$
                     \chi_{11}(KG(15,5))=37 .
$$
This is a reduction of the test for all folds. The test itself
still has to be proved.

Use [the weight reduction](fifteen-weights.md#result) and suppose
there is a triple mark at $x$. There are four through seven other
marks, all units, by [the center count](surplus-fifteen.md#result).
Use maximal classes. Assign each large class, of size above 726,
to a maximum-degree point. Of the $6+W$ classes, let $j$ be the
number of small ones. Let $S$ consist of the $s$ points with a
surplus assignment, one more than their weight. Each other point
has at most its weight assigned. Let $D$ consist of points whose
weights exceed their assignments. Their total shortfall is
$d=j+s-6$. Call points outside $D$ full, including $S$.

By the [choice on fourteen](middle-fifteen.md#result) we have
$j\ge5$, leaving 27 rows. Here are the counts with the number
of cycle comparisons used below. Run
`leancap-run python3 -B triple_fifteen.py` after the quoted tests.

| $s$ | $j$ | Rows | Cycle comparisons |
|---:|---:|---:|---:|
| 0 | 6 | 2 | 91 |
| 0 | 7 | 1 | 6 |
| 1 | 5 | 13 | 20945 |
| 1 | 6 | 4 | 2160 |
| 2 | 5 | 5 | 0 |
| 2 | 6 | 2 | 0 |

Call a small class **medium** if its charge $1001-|F|$ is at
most 329. By the [672-member theorem](wide-fifteen.md#theorem)
it is either a triangle or has at most 55 exceptions at a fixed
center, all containing a triple apart from at most two sites.
At charge at most 304 the allowance goes down to one. A triangle
can be assigned at any of its three points, requiring just the
opposite pair for the exceptions.

## Schedules with at most one surplus point

For $s\le1$ we have $d=0$ or $1$. When $d=1$ the only shortfall
is at $x$. We show that $d=0$ is impossible, and for $d=1$
**no medium class can be assigned at $x$**.

Otherwise replace all large classes by full stars and, for $d=1$,
do the same with a medium class assigned at $x$. Remove $S$.
All mark units remaining are paid exactly and $6-s$ other classes
must supply ordinary demand on $15-s$ points, up to the exceptions
of the replaced classes. We can make every such exception unstable
in one cyclic order. The stable sites require $7-s$ colors by
Schrijver's theorem.

Here are the inputs to the [linear forest test](five.md#a-general-cycle-lemma)
in `cycles` of [the checker](triple_fifteen.py).

* Use the [table of large types](link.md#keeping-the-number-of-exceptions-in-the-price-table)
  at fifteen with their original charges, at least 275 per small
  class and total budget 3003. As before omit common quadruples
  at strict centers. For the $g$ exceptions of a class use $g$
  individual sites or one common trace of size at least two.
  When the common intersection has size three and $g=4$, two
  four-sets suffice by the [tail graph argument](paired-cycles.md#leaving-only-ordinary-demand).
  For $g\ge5$ [one four-set and one site](projection.md#longer-lists)
  suffice. Prescriptions lost in restricting the ground can
  be omitted.
* Count singleton Hilton–Milner exceptions individually. At
  unit centers one can also cover any four or fewer of these
  exceptions by one pair. Indeed they are five-subsets of a
  common six-set. With six marks this follows from
  [repair](repair.md#one-exception). With seven marks the rows
  have at least three distinct unit centers of such classes.
  The [block argument](few-units.md#six-point-blocks-of-unit-centers)
  is particularly simple here. For one chosen class per center
  the exceptions intersect automatically. If the exception at
  $a$ contains a chosen center $b$, the class at $b$ serves it,
  hence by equal-weight repair also serves its exchange of $b$
  for $a$. This last site must be the exception at $b$. Thus a
  block contains the centers of its group and omits at most one
  chosen center. There cannot be two groups. Varying any choice
  while keeping another fixed gives the same block even for
  repeated centers.
* For $d=1$ test both a pair and a triple with two extra sites.
  When the initial slack above minimum charges is at most 29,
  use one extra site since every small class then costs at most
  304.

Every comparison in the table admits a schedule.

## Deleting up to three medium classes

Now $s\le1$ and $d=1$. Put $k=3-s$. There are at least $k$
medium classes since each other small class costs at least 55
above 275. Choose $k$ medium classes. All their possible centers
used above are full. Delete $S$ and the chosen centers, padding
with ordinary points having no assignments to reach three
points. Delete all large classes there and the $k$ classes.
The number deleted is exactly three plus the deleted weight,
even with repeated centers. On twelve points the remaining
palette therefore needs [ten losses on every matching](ten-losses.md#theorem).

Choose centers and prescribe at most $k$ disjoint matching edges
to hit the traces still present. Here is why this always works.

* Up to three fixed triples admit such edges by
  [the three-triple argument](fourteen-centers.md#four-large-classes-on-one-matching).
  If two share a pair use it, otherwise apply Hall's theorem
  with two representatives per triple.
* A triangle meeting a prescribed triple can use a point of
  intersection as its center. That triple vanishes. For two
  intersecting triangles choose a common center for one and a
  different vertex for the other. The second triangle now
  vanishes.
* After either simplification there is at most one fixed pair
  and one further trace. A triple is hit by that pair or has
  two points off it. A further triangle can use a vertex on
  the pair if they meet, killing the pair, or any vertex if
  disjoint. When no simplification applies the triangles are
  disjoint from each other and the prescribed triples.

With $s=1$, even counting all extensions of large-class four-sets
individually, there are at most **16** sites left. The test
`at_most_one_surplus` takes the allowances on all large classes
deleted, with the entire slack available, and adds $k$ or $2k$
extra sites by the charge rule above. A uniform completion of
at most two prescribed edges retains each site with probability
at most $4/7$. Hence the expectation is below ten. With $s=0$
the same count is at most **six** before completing the matching.
This finishes these rows.

## Two surplus points

Here $s=2$ and $d=1$ or $2$. We show that **every medium class
has a fixed center in $D$ and at most 55 exceptions there**.

Suppose such a nontriangle has a full center $y$. Delete $S$
and $y$, padding to three points as above, and take all their
large classes and this medium class. For a triangle choose a
full center $y$ of weight at most one. This is always possible
because the union of $D$ and $\{x\}$ has at most two points.
Again every matching on the remaining twelve points must retain
at least ten losses.

Let $a,q$ be the individual sites and four-sets allowed for the
removed large classes by the [original table](surplus-fifteen.md#three-deletions),
with all available slack. Use the [single prescription bounds](ten-losses.md#ignoring-a-pair-or-triple)
and the [mixed table](no-surplus.md#mixed-prescriptions-on-twelve-points).
In `two_surpluses` one of the following tests succeeds for
every relevant choice.

* For the triple with at most two extra sites use
  $7(a+2)+54q\le236$. Alternatively hit the triple and up to
  three four-sets. In this matching pool each site survives
  with probability strictly below $6/8$ by the mixed table.
  It suffices that $6(a+2)\le8(10-4\max(0,q-3))$, since a
  remaining four-set costs at most four on the matching.
* For the opposite pair use $2a+14q\le52$. Alternatively hit
  the pair and up to three four-sets, possible by the same
  table, with $a+4\max(0,q-3)\le9$.

This proves the center assertion. Finally count ordinary demand
on the $n=13-|D|$ points off $S\cup D$. Replace all large classes
by stars, using their allowances $a,q$ again, now for the entire
collection. If $t$ small classes are outside the medium range,
we need
$$
   \binom n5 \le (j-t)55+tU_n+a+(n-4)q,\qquad
   U_{11}=210,\quad U_{12}=293.
$$
The two caps are Erdős–Ko–Rado and the
[projection theorem](projection.md#theorem). After paying the
large charges, allow one class outside the medium range per
55 units of remaining slack. For $j=5$ the right side is at
most 767 on twelve points. For $j=6$ it is at most 582 on
twelve and 349 on eleven. Each is insufficient. This excludes
the triple mark.
