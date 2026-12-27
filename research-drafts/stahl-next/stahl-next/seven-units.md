# Seven or eight small classes with unit marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

This is an independent check of part of [the no-surplus proof](filled-units.md#result).
It includes the two extra distributions at support nine without
the six-point block bound. The argument for one forbidden triangle
vertex also applies when the family of full points is smaller.

At order fifteen take a [minimum-mass first failure](heavy.md#theorem).
There are [only unit marks](unit-fifteen.md#result). Make
the classes maximal and assign each large class, of size above
726, to a maximum-degree point. **If no point gets more than
its weight, there are nine or ten small classes.**

Indeed the number $j$ of small classes is at least seven by
[the unpaid mark](paid-fifteen.md#result) and at most ten by
[the distribution count](low-fifteen.md#result). We exclude
seven and eight. Each full mark has one large class. Let $D$
consist of the other marks, so $|D|=j-6$. All points outside
$D$ will be called full. Of the small classes, call those of
size at least 672 medium.

Run `leancap-run python3 -B seven_units.py`, with the earlier
[replays through weight two](unit-fifteen.md#replaying-the-reduction).
In `rows` take the no-surplus distributions, imposing the
[Hilton–Milner center limits](unit-fifteen.md#the-last-distributions).
At support five disallow a common four-set of exceptions at any
mark by [the four-leaf exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
At support six with a Hilton–Milner class allow a common
four-set at only one other center, by [moving the class](moving-hm.md#theorem).
We may designate that center since the others are interchangeable.
There are 14 distributions with seven or eight small classes.

## Paying every unit

Use the [original descriptions](wide-fifteen.md#theorem) for
the medium classes. At a triangle offer all three vertices with
the opposite pair as trace. Otherwise use a fixed center with a
triple as trace and at most one outlier, allowing two if the
class costs at least $305=275+30$. A small class outside the
medium range costs at least $330=275+55$.

Suppose we can assign a distinct medium class to each point of
$D$ using the choices just given. Replace those classes and the
large classes by stars. Six classes would have to pay ordinary
demand up to the exceptions. A cycle making all exceptions
unstable contradicts Schrijver's theorem.

In `cycles` use the [large list splits](paid-fifteen.md#charging-the-lists),
charging Hilton–Milner exceptions individually. Pay $275j$
and the large charges from 3003. Include the chosen pairs and
triples, one site per triple and the second site at extra cost
30 from the remaining budget. The [forest schedule](five.md#a-general-cycle-lemma)
applies in 2687 comparisons.

In the other seven we have five marks, $j=8$, at most seven
large exceptions altogether, and at most 98 left after the
initial charges. Only two fixed centers each costing at least
305 could escape. If an assignment exists, **every** medium
class offering a point of $D$ therefore has such a fixed center.
Indeed it could replace the assigned class there, keeping the
other one. At most three classes use $D$. At least two do,
leaving at most 38 extra, so all eight are medium. Choose three
classes offering only full points. Their outliers cost at most
four sites together. With the seven large exceptions the price
is at most eleven, impossible by the next test.

## Deleting three medium classes

Take three classes offering only full points. Delete the three
classes, a center for each, and all large classes at those centers.
Pad with ordinary points if necessary to reach twelve points.
This leaves three colors above the remaining weight, requiring
[ten losses on every matching](ten-losses.md#theorem).

Give each full mark price $w=a+5q$ for $a$ individual sites
and $q$ four-sets in the [large allowances](two-surpluses.md#charges-before-choosing-a-center)
at that mark. The price is at most six, and $a+7q\le8$.
Ordinary points cost zero. Price each medium class at its
**most expensive** offered point, adding its outlier allowance.
If the three prices sum to at most twelve we have a contradiction.
Indeed choose centers to hit all surviving traces with at most
three matching edges by the [three-class argument](triple-fifteen.md#deleting-up-to-three-medium-classes).
Uniform completion costs at most $4/5$ per price unit in expectation,
including four per four-set.

Here are three refinements.

1. **Three triangles always suffice.** Use the
   [three-triangle choices](filled-double.md#three-triangles-or-at-most-two).
   With disjoint triangles at most two are entirely marked since
   there are at most eight full marks. Otherwise choose at most
   two charged centers except when at most one prescribed edge
   remains. With at most one edge, even three charged centers
   and two extra sites cost at most $(3\cdot8+2)8/21<10$ in
   expectation, by the [one-edge probabilities](ten-losses.md#ignoring-a-pair-or-triple).
2. **Two triangles choosing the same most expensive mark** can
   count it just once beside a fixed class. With at least two
   common points delete two of them and use the one-edge bound.
   Otherwise choose the common point for both. The opposite
   pairs are disjoint. If the triple cannot be hit along with
   them it must meet both. Choose the point of the triple in
   one opposite pair as center of that triangle and the common
   point for the other. The first triangle and the triple now
   disappear. Use the one-edge bound again.
3. **Three fixed centers with a class costing at most 281.**
   That class has either a common triple or at most three
   exceptions. Test both alternatives. In the first save its
   outlier. In the second allow three sites in its place and
   use the [two-triple table](mixed-lists.md#theorem).

## From one-point bounds to three prices

An assignment at $D$ is now impossible. With $j=7$ no medium
class offers any point of $D$. With $j=8$ all such offers are
at a single point, except possibly for one class offering both
points with no other class offering either.

Try all [large allowances](two-surpluses.md#charges-before-choosing-a-center)
at each full mark in `budgets`, sorting the choices within each
kind of mark. Use the initial budget as above. Write $c_v$
for the fourteen-point charge of the large class at $v$, zero
when absent. By the [one-point count](filled-double.md#how-many-can-use-a-deficit-point)
put
$$
 B=552j-2002-715(j-6)-\sum_v c_v.
$$
The room for capacity reductions is $B$ at an ordinary point,
$B+c_v+a_v+10q_v$ at a full mark and $B+715$ at a point of
$D$. Ignore negative budgets. An offered vertex costs 332,
a fixed center 497. Hence for $j=8$ at most
$\lfloor(B+715)/332\rfloor$ medium classes offer a point of $D$.

Allow any number of nonmedium classes at cost 55 each from
the remaining budget. Let $k$ be the number of medium classes
guaranteed to offer only full choices. Except for the case
treated below we have $k\ge3$. Let $R$ be the budget left after
the nonmedium charges.

First [bound the three cheapest](filled-double.md#pricing-three-classes-with-full-choices)
among $k$ by taking each full price as many times as the 332
bound allows, adding $k$ zeros, and taking the smallest three
of the $k$ largest. Add $3+\min(3,\lfloor R/30\rfloor)$ for
the outliers. If this is too large, try zero through two
triangles. Record a most expensive choice for each, and a
center per remaining class, grouping ordinary choices into one
position. Deduct 332 and 497 respectively from the corresponding
marked rooms. Try each subset of the fixed choices at extra
cost 30, allowing a second outlier for each. Test all trios.

Finally, if needed, spend seven per remaining fixed class
that could cost at least 282. Choose as many as possible, since
forgetting the cheaper type only weakens the test. For any
other fixed class the third refinement is available. This checks
324 comparisons by the first bound and 144 by refinement,
including 24 choices using the last step.

## One forbidden triangle vertex

Given three classes with the trace descriptions above, suppose
one is a triangle $A$ with a single forbidden choice $d$ of
center. The other two either have fixed centers outside $d$ or
are triangles avoiding $d$. One may delete one allowed center
for each and hit all surviving traces by at most three disjoint
edges **unless both other classes have fixed triples containing
$d$**. Outliers are counted separately. Call each allowed
vertex full.

* For three triangles use the earlier choices. Every common
  point is full, and $A$ has two full choices.
* With another triangle and a fixed triple, an intersection
  between the triangles permits killing one by a common point
  and a further full vertex. Otherwise if the triple meets a
  full triangle vertex, delete that vertex. In the remaining
  case the two opposite pairs meet the triple at most at $d$.
* With two fixed triples choose a vertex of $A$ other than $d$
  on either triple if possible. Otherwise the opposite pair
  meets at most one triple if they do not both contain $d$.
  Hit that triple by its free pair when necessary and the
  other by an equal or disjoint edge.

## Four triangles at one unpaid point

The only case with lower bound $k<3$ has five marks, $j=8$,
two nonmedium classes, $B+715=1330$ and two individual
exceptions at each full mark. If at least three classes offer
only full choices, the preceding enumeration works with $k=3$.
Otherwise four medium classes offer a single point $d\in D$.
All four are triangles since $3\cdot332+497>1330$. Their
other vertices are full. The room at any full point is at
most 740, so at most two triangles use it.

Use the preceding argument with the other two medium classes
$F,G$ offering only full points and a triangle $A$ at $d$.
In each successful case the large exceptions and outliers
together cost at most $6+4=10$ before uniform completion
with up to three prescribed edges.

If both triples contain $d$, choose two of the four triangles
whose opposite pairs at $d$ are equal or disjoint. Otherwise
four distinct pairwise intersecting edges have a common
endpoint, contrary to the room bound. Delete $d$ and the
centers of $F,G$, padding to three points. Remove $F,G$,
the two chosen triangles and all large classes at the deleted
points. The extra medium deletion pays for the unit at $d$,
again leaving three colors over the surviving weight. Both
triples disappear and the opposite pairs can be hit together.
At most four large exceptions and four outliers remain. This
is the final contradiction.
