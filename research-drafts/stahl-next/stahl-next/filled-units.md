# A surplus point is necessary at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) on fifteen
points, assign every maximal large class, of size above 726, to
a maximum-degree point. There must be **exactly one surplus
point**, with one more assignment than its weight. There is at
least one unfilled mark unit and at least six small classes.

The [upper bound](last-triples.md#result), [unfilled unit](paid-fifteen.md#result)
and [case of a double mark](filled-double.md#result) are known.
We exclude no surplus when all marks are units. Run
`leancap-run python3 -B filled_units.py` after the cited checks.

## The two ways to choose centers

Write $W$ for the number of marks. Of the $6+W$ classes, $j$
are small. There are $d=j-6$ unassigned marks forming a set $D$,
with $1\le d\le4$. Call the other points full, including the
ordinary points. Each full mark has one assigned class.

Use the [large-class table](two-surpluses.md#charges-before-choosing-a-center)
and charge $1001-|F|$ per class on fifteen, at most 3003
altogether. The [remaining distributions](low-fifteen.md#result)
have $5\le W\le9$. At five marks use only the last four rows
of the table by the [four-set exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
At six, seven, eight and nine marks there are at most
$1,3,4,6$ Hilton–Milner classes respectively by
[two unit centers](two-hm.md#theorem), [missing columns](thin-three.md#six-point-blocks-of-unit-centers)
and [six-point blocks](few-units.md#six-point-blocks-of-unit-centers).
With six marks and one Hilton–Milner class at most one other
class uses a row of charge 180 or 200 by
[moving its center](moving-hm.md#theorem).

Call small classes with charge at most 329 medium. A triangle
offers each of its three vertices as center, with all exceptions
containing the opposite pair. At a fixed center any other medium
class has [at most 55 exceptions](wide-fifteen.md#theorem).
One triple covers them up to one outlier through charge 304
and up to two through charge 329. Through charge 281 use either
a triple with no outliers or at most three individual sites.
We use these choices in two ways.

**Assignment.** Give each point of $D$ a distinct medium class
offering it. Replacing these and the large classes by stars
leaves six classes covering ordinary demand apart from the
exceptions. We need a cycle making all exceptions unstable,
since Schrijver requires seven colors. The calculation
`schedules` uses the [large class schedules](paid-fifteen.md#charging-the-lists)
with individual Hilton–Milner sites, the charge allowances
above and $275j$ for small classes. Let $r$ be the remaining
budget for extra small charges in each schedule.

Use a pair per assigned triangle, a triple plus one site per
assigned nontriangle, and one extra site for each of the latter
of charge at least 305, at additional cost 30. The
[forest test](five.md#a-general-cycle-lemma) succeeds in each
of the following cases.

* At $j=7$ any assignment works.
* At $j=8$ any assignment works unless $r<120$ and both classes
  have charge at least 305.
* At $j=9,10$ with both kinds of assigned classes, or with
  triangles only, it suffices that the prescribed triangle
  pairs form a linear forest, ignoring repetitions. With up
  to two pairs this holds automatically. With at least three,
  start with those edges and allow no reservations from them.
* At $j=9,10$ with only nontriangles and **two available at each
  point**, choose the cheaper at each. This costs 60 of $r$ for
  every second outlier, since their centers are fixed.

The upper bound on $r$ uses the original length and intersection
table independently of the coarser table used in the deletions
below. For instance the test at $j=8$ says that if some assignment
exists, either it works or **all** medium classes offering a
point of $D$ have charge at least 305 and there are at most
three of them. Indeed any unused such class can replace the
one assigned at a point it offers.

**Deletion.** Delete three points and the large classes there.
Delete also three medium classes **plus one per deleted point
of $D$**. This leaves three names above the remaining mass.
By [ten losses on every matching](ten-losses.md#theorem), no
perfect matching of the twelve remaining points may retain
fewer than ten deleted exceptions. We will choose the deleted
classes with centers among the deleted points. A trace containing
a deleted point needs no matching edge.

## Room at one point

Use the [single deletion bound](filled-double.md#how-many-can-use-a-deficit-point).
For large class $i$ let $c_i$ be its charge allowance on fourteen,
and $(a_i,q_i)$ its individual sites and four-sets. Put
$$
             b=552j-2002-715(j-6)-\sum_i c_i .
$$
At each ordinary point use room $b$, at each point of $D$ use
$b+715$, and at the center of class $i$ use
$b+c_i+a_i+10q_i$. Each offering triangle uses at least 332
of this room, and a fixed nontriangle center at least 497.
These tests hold at every point simultaneously.

The checker verifies the following bounds.

* Every full point has room below $829=332+497$. It occurs at
  most twice, and if it centers a nontriangle it offers nothing
  else.
* At $j=8$ room for four offerings at a point of $D$ is possible
  only with five marks, three large classes costing 215 each
  and room 1330. All four offerings are then triangles.
* At $j=9,10$ the room at $D$ is at most 1290. Thus each point
  offers at most three classes, at most two nontriangles, and
  three offerings include at most one nontriangle. Each
  ordinary point occurs at most once. At $j=9$ either there
  are just two full marks or every full point occurs at most
  once. At $j=10$ every full point occurs at most once.

## Three classes with only full choices

Call a medium class full if it offers only full points. There
cannot be as many as $k$ full classes in the following table,
where $l$ small classes are outside the medium range, spending
at least $55l$ extra. At nine $l\le1$ and at ten $l=0$.

| $j$ | $k$ | Distributions | Schedule tests | Charge budgets including $l$ |
|---:|---:|---:|---:|---:|
| 7 | $7-l$ | 7 | 1596 | 366 |
| 8 | $5-l$ | 5 | 489 | 79 |
| 9 | $4-l$ | 2 | 124 | 16 |
| 10 | 3 | 1 | 20 | 2 |

To prove this, take $k$ such classes. For any three we can
delete one center each, padding with ordinary points to reach
three. Use the [choice of three traces](triple-fifteen.md#deleting-up-to-three-medium-classes)
to hit all remaining traces with up to three edges. Give the
center of large class $i$ price $a_i+5q_i$, at most six, and
ordinary points price zero. If the sum of the three maximum
prices plus outliers is at most twelve, a uniform completion
has expected loss at most $48/5$, as in
[pricing three classes](filled-double.md#pricing-three-classes-with-full-choices).

**Three full triangles** are always enough. Use the
[three-triangle argument](filled-double.md#three-triangles-or-at-most-two).
For three disjoint triangles there is an ordinary option since
there are at most seven full marks. In all cases either at
most two full marks need deletion or at most one edge needs
prescription. Two prices sum to at most twelve, and with one
prescribed edge each price unit costs at most $8/15$ in
expectation, so even eighteen suffice.

**Two full triangles sharing a mark**, beside a full nontriangle,
suffice when there are at most five full marks. If the triangles
share two points, delete both common points to kill both traces.
Only the nontriangle trace remains. With up to three large lists
and two outliers the [one-triple table](mixed-lists.md#theorem)
suffices. Otherwise they use five points. The nontriangle center
is outside them by the room bound. Either this center is ordinary
or some vertex of the triangles is ordinary. Delete the shared
mark and a different vertex of one triangle, taking an ordinary
vertex if available. With the nontriangle center this deletes
at most two full marks, leaving at most a pair and a triple.
The same table permits the two large lists and two outliers.

### The price calculation

For the remaining cases `pricing` takes zero, one or two full
triangles among the $k$, trying a maximum-price center for each,
including price zero. Charge these choices against the room at
the corresponding full marks. For the other $k-t$ classes take
the $k-t$ highest remaining prices, padding with zeroes. Use
only marks with room for a nontriangle and no selected triangle,
at most once each. This dominates the sorted actual prices for
the nontriangles.

Try every choice of three entries. With $u$ nontriangles add
$u+\min(u,\lfloor R/30\rfloor)$ sites for their outliers, where
$R$ is the remaining budget after the large charges, $275j$
and $55l$. In 10,141 tests there is a bill at most twelve.
In 1,254 cases two triangles have a shared full mark as above.
The three remaining tests all have only nontriangles.

| $j$ | Full mark prices | $k$ | $R$ |
|---:|---|---:|---:|
| 8 | $2,2,6$ | 3 | 8 |
| 7 | $5,5,5,5,5$ | 6 | 23 |
| 8 | $5,5,5,5$ | 5 | 3 |

In the first row at least two classes cost at most 281. In the
last two rows some center is ordinary and we can choose it with
two others costing at most 281, since each higher charge spends
at least seven. If the two cheap classes both allow a triple
with no outliers the price test passes with at most one outlier.
Otherwise use three individual sites for one of them. Two
triples now suffice. Beside them we have at most five individual
sites from medium classes, and either one four-set with five
individual sites or two four-sets from the large classes.
Both bounds fit the [two-triple table](mixed-lists.md#theorem).
This proves the stated bound on full classes.

## Seven or eight small classes

Let $u$ count the medium classes that offer a point of $D$.
At $j=7$ we have $u\ge1$, an immediate assignment. At $j=8$
we have $u\ge4$. The assignment test therefore implies that
one of the two points is unavailable. Four triangles offer
the other point, say $y$, and the large classes cost 215 in
the table.

Delete $y$ and these four triangles. The four opposite pairs
are on full points, with degrees at most two and degree two
possible only at the three full marks. Two more full points
can be deleted so that the remaining pairs are disjoint.
Indeed delete the vertices of degree two if there are at most
two. With three, some edge joins two of them, so deleting
one end and the third vertex suffices. Pad with ordinary
points if needed. Match the remaining pairs. There are at
most four large exceptions at the two other deletions. This
contradicts the matching bound.

## A matching for five of six prescriptions

On thirteen points take six prescriptions, at least four
pairs and the rest triples. In the multigraph of pairs suppose
all degrees are at most two and at most two points have degree
two. **One point deletion and a matching hit at least five
prescriptions**. We may forbid deletion of any one point $v$
outside all the pairs. A hit uses the deleted point or contains a
matching edge, and the matching on the remaining points can
be completed arbitrarily. The matching may use $v$.

With six pairs delete a vertex of degree two if necessary
and ignore at most one remaining collision. With five pairs,
delete a point to hit all pairs unless there are two separate
two-edge paths. With four pairs already compatible, hit a
triple by deleting one of its points different from $v$.
Repeated equal pairs are compatible and
their endpoints have no further edges.

For five pairs with two separate paths, if the triple meets
either path, delete that common point and ignore one pair
from the other path. Otherwise delete the middle of the first
path, take an edge of the second and hit the last pair and
the triple together. A pair and a triple always admit such
a matching.

For four pairs with a collision and two disjoint triples,
delete a degree-two point involved in a collision. Take any
one remaining pair and hit both triples, using the two points
off that pair if needed. For intersecting triples, delete a
common point different from $v$ whenever that leaves at most
one collision.

Suppose there is just one collision and the triples meet only
at $v$. Delete the middle of the two-edge path and match the
two isolated pairs. If neither triple can also be hit, each
must take exactly one point from each isolated pair alongside
$v$. Thus the pairs can be written $p_1p_2,q_1q_2$ and the
triples $vp_1q_1,vp_2q_2$. Delete $p_1$ instead. Match
$vp_2,q_1q_2$ and one edge of the path. This hits both triples
and three pairs.

It remains to consider two degree-two points involved in
collisions. The pairs then form a three-edge path and a
separate edge, or two separate two-edge paths.

* For the three-edge path, if either triple meets an internal
  vertex, delete that vertex and hit all four pairs. Otherwise
  the two triples must both contain both endpoints. Indeed
  deleting an internal vertex leaves the far end edge and
  the separate edge. A triple missing either edge could be
  hit with both. Delete a common endpoint, leaving at most
  one collision.
* For two separate paths the common points of the triples
  avoid both paths. With two common points pair them, delete
  the middle of one path and take an edge of the other.
  Otherwise the unique common point is outside both paths.
  Some path edge misses one of the triples, since to meet
  both on every edge all six path vertices would have to
  lie among the four noncommon points. Delete the middle of
  the other path, take this edge and hit both triples. First
  hit the triple possibly meeting the edge, then use the two
  noncommon points of the other triple.

## Hall's condition at nine and ten

At $j=9$, the full class bound gives $u\ge6$. A pair of
points of $D$ with at most one class between them would leave
at most four such classes altogether. The only possible
failure of Hall's condition is a point with no class. The
other two points then offer three distinct classes each,
all six different, with at least four triangles by the
room bound. Delete both points. The triangles leave opposite
pairs on full points, with at most two vertices repeated
and none used three times. Use the matching just proved,
with a triple for each nontriangle and an arbitrary triple
if its trace disappeared. Forbid deletion of the unavailable
point of $D$, which is outside all the pairs. See the
[independent check](Fifteen-Repairs.md#keeping-the-unavailable-point).
Delete the chosen third point and
the five classes with hit prescriptions. Only one large list
can have been deleted, costing at most five on the matching,
and there are at most four outliers. This is impossible.

At $j=10$ we have five marks, $u\ge8$ and every small class
is medium. A pair with at most one class between them would
give $u\le7$, and a triple with at most two would give
$u\le5$. If one point $v$ is unavailable, at least four
of the classes are triangles. Indeed three other points
must offer at least eight classes, so at least two of them
offer three each. Each of these two offers at most one
nontriangle, the third at most two.

Count at $v$. The large class at a different point has at
most three exceptions, giving at most $\binom{13}3+3=289$
members through $v$. Each nontriangle similarly gives at
most $286+55=341$. A triangle missing $v$ among its vertices
contributes at most $3\binom{11}2+11=176$. But
$$
               289+6\cdot341+4\cdot176
                   < 2\cdot1001+4\cdot286 ,
$$
the required demand at $v$. This proves Hall's condition.

## Choosing an assignment with a linear forest

At both values of $j$, any individual offering class can
be included in a complete assignment. Start with any such
assignment and replace the class at an offered point if
needed. One can in particular insist on a fixed nontriangle
at each of any number of distinct points offering one.

If all $u$ offerings are nontriangles, each point offers
exactly two by the room bounds and $u\ge2d$. Use the cheaper
assignments in the cycle test. If both kinds are present we
can always get a mixed assignment by one replacement in a
homogeneous one.

At $j=9$ this leaves only triangles. Some offering triangle
contains an ordinary point. Otherwise at least eighteen vertex
occurrences would fit into at most nine occurrences in $D$
and at most six at the full marks. Use such a triangle in the
assignment. Of the three opposite pairs one contains an
ordinary point occurring just once. Thus there is no cycle.
No full vertex occurs three times and each point of $D$ is
absent from its own opposite pair. The pairs form a linear
forest as required.

At $j=10$ if two points offer nontriangles we can arrange
an assignment with one or two triangles when triangles occur,
using one replacement if the initial assignment has none.
Otherwise, among the $u\ge8$ classes at least four offer just
one point of $D$ each, since there are at most twelve occurrences
there. These single choices involve at least two points.
If no nontriangle occurs, assign two such triangles at different
points. If just one point offers a nontriangle, assign it and
use a single-choice triangle at another point. Each required
single choice can be installed independently.

In either case at most two opposite pairs meet $D$, and the
other pairs are disjoint from each other and from these two,
since every full point occurs at most once. This is again a
linear forest. All the assignments now contradict the cycle
test, finishing the proof.
