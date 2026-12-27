# An unpaid unit at sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) on sixteen
points assign every class of size above 936 to a maximum-degree
point. For **every** such assignment, some point has fewer classes
than its weight. Thus if $j$ classes have size at most 936 and $s$
counts assignments in excess of weights, then
$$
                          j+s\ge8.
$$
If $j=5$, there are **three distinct excess points**, with one
excess assignment apiece, and a single unit goes unpaid.

Use [the five-class result](Lower-Five.md#theorem) and
[the assignment bound](Lower-Four-Lists.md#consequences-for-short-lists-and-centers).
Thus $5\le W\le8$ with at least five marked points and at most
one double, $j\ge5$, and $s\le3$. Call a class small if its size
is at most 936, large otherwise. Reserve at each point $x$ as
many large classes assigned there as possible up to the weight
$e_x$. There are $7+W$ classes, so the unpaid units total $j+s-7$.

## Two more size tests

For an intersecting family of five-sets on sixteen points use
the following descriptions.

* S allows at most eleven exceptions at a center.
* T allows all but at most two exceptions at a center to contain
  a fixed triple.
* Q allows every exception at a center to contain one of two
  fixed four-sets.
* P means all but at most one family member use at least two
  vertices of a fixed triangle. At any vertex of the triangle
  the exceptions use the opposite pair apart from at most one
  outlier.

At size **840** at least one description works. At size
**854** we can omit Q, increase the S allowance to thirteen,
and take P without any outlier.

To prove this, take a maximum-degree center $x$ and let $g$
count its exceptions. Use [the 830-member proof](Lower-Five.md#the-size-gap),
which gives $g\le287$ and two points each missing at most
one exception if $g\ge23$. In particular $K(g,10,4)\le g+525$
at the first threshold. For $27\le g\le67$ the same shadow
test forces at least one point present throughout and three
present in at least $g-1$ exceptions each. This gives T.
For $g\le26$ use [the greedy prefix test](thirteen.md#small-exception-lists)
off $x$, with the additional [two-four-set test](size-375.md#the-lower-range)
when indicated. Run `leancap-run python3 -B lower16_paid.py` for
all comparisons here.

| Size | Charge limit | $g$ checked | Tests | Prefixes |
|---:|---:|---:|---|---:|
| 840 | 525 | 12–26 | T or Q | 38499 |
| 854 | 511 | 14–26 | T | 14391 |

If $g>67$, the shadow gives $g\ge189$. Some pair $y,z$ occurs
in at least 187 exceptions. Two members using $x$ and missing
$y,z$ would rule out $K(2,9,3)=112$ of the 286 possible
exceptions through this pair. Thus at most three members are
outside the triangle on $x,y,z$. Even two outside members cost
at least 112 sets from the triangle. Indeed if each uses the
same single vertex of the triangle, apply the same shadow
bound at that vertex. If they use different vertices, each
forbids 84 sets through the opposite pair, in disjoint lists.
A member missing all three forbids at least that many through
each pair. This would give size at most $936-112+3<840$.
One outlier gives size at most $936-84+1<854$, as required.

## When five classes are small

Then $s=2$ or 3. Take any projection obtained by deleting some
of the $s$ excess centers, including the option of no deletion.
**At most one small class on the projection has any of S, T,
Q, P** with the allowances of the 840-member test.

Indeed suppose two have such descriptions. Use all $s$ excess
large classes. If $s=2$ the marks are paid, so use the two
special classes as well. In choosing their centers, if two P
triangles meet, put one center at a shared vertex and the
second at a different vertex. This kills one opposite pair.
For disjoint triangles take any centers. With $s=3$ one weight
unit at a point $v$ remains unpaid. If either special class can
be placed off $v$, use just this class with that choice. This
includes every P. Otherwise use both special classes at $v$,
one serving as the missing reservation.

Delete the resulting centers, padding with ordinary points
to four. Drop also all reservations at the deleted points.
Thus $4+h$ classes are dropped for deleted weight $h$.
By [the core bound](Lower-Cores.md#theorem), after returning
classes to replace empty retained restrictions there are at
most four positive lists. The surviving P pairs are disjoint.
A vanished prescription leaves only its outliers.

Use [the mixed table](mixed-lists.md#theorem) and
[the disjoint pair row](Opposite-Repairs.md#two-exceptional-families-together).
Without the specials we have at most 36 sites, below
[44](Matching-44.md). With one or two specials the following
rules check that at most nine entries survive on some matching,
contrary to [ten losses](ten-losses.md#theorem).

* With $k=1,2$ specials, allow $4-k$ large lists, each either
  four sites or a four-set and one site. Thus with $q$ of the
  latter use $4(4-k)-3q$ individual sites.
* Add eleven sites for S, two four-sets for Q, one triple and
  two sites for T, one pair and one site for P. A lost trace
  may be replaced by an arbitrary trace, keeping P pairs
  disjoint when necessary.
* These counts fit the tables directly except when two Q
  specials give six four-sets in total. Replace one four-set
  by eight sites, giving five four-sets and ten sites.

Consequently at least four of the five small classes cost
at least $526,330,199$ respectively on sixteen, fifteen and
fourteen points in these projections. Here the charge on $m$
points is the shortfall from $\binom{m-1}4$. For the latter two
orders use [the fifteen-point](wide-fifteen.md#theorem) and
[fourteen-point](wide-fourteen.md#theorem) thresholds of 672
and 517. The fifth class costs at least $429,270,157$ by
[projection](projection.md#theorem). The argument works also
when $s=3$ and the deleted excess centers need padding by an
ordinary point to reach two deletions. Include that point in
the final four.

## Repeated excess centers

If $s=2$ and the centers agree, delete just that point and
the large classes assigned there. On the remaining fifteen
points of weight $w\ge4$ the palette has $5+w$ names. Up to
four removed lists cost at most twelve sites each, so the
available charge is
$$
        5\cdot1001-\binom{15}5+48=2050 .
$$
The small classes cost at least $4\cdot330+270=1590$, and
the remaining $w$ large classes cost at least $125w$, too much.
Here and below use the [large charges and loss allowances](Lower-Five.md#charging-subsets-of-the-three-centers).

If $s=3$ and fewer than three centers occur, delete two points
covering them, padding as needed. The [same comparison](Lower-Five.md#testing-a-fourth-center)
as for four small classes gives a budget of at most 924.
Even the five small classes alone cost $4\cdot199+157=953$.

## If every weight were paid

Then $j+s=7$, so $j=5,6,7$ and all excess centers are distinct.
Replace all large classes by full stars and delete the $s$ excess
points. The $j$ small classes must provide ordinary coverage on
$j+9$ points up to the losses in the large exception lists. If one
cycle makes these losses unstable, the stable sites need at least
$j+1$ colors by Schrijver's theorem.

**Five small classes.** Use the [seven large rows](Lower-Five.md#charging-subsets-of-the-three-centers).
Take multisets of $W+2$ rows within the original budget
$5187-429-4\cdot526$. On fourteen points, if the large lists
use $a$ sites and $q$ four-sets, require $a+3q\ge24$ by
[seven pairs](paired-fourteen.md#theorem). At weight five at
most two rows among the first three are possible since they
must have ordinary centers.

There are 76 such multisets at weight five and nine at weight
six, with none at seven or eight. In every weight-five case
deleting a single ordinary center from the first three rows
violates the fifteen-point budget. Indeed if the remaining
large charge is $F$ and the removed row uses $u$ sites and
$v$ four-sets, we need
$$
                     F+270+4\cdot330\le3003+u+11v .
$$
The checker finds a violating row in each multiset.

At weight six at least six of the eight rows are among the
first three, and all remaining rows have at least three exceptions
with a common triple. Thus we need just two triples and at
most seven four-sets, shrinking traces as needed. The
[nine-prescription cycle](Lower-Five.md#nine-prescriptions-on-thirteen-points)
works unchanged on fourteen points. In the case without shared
pairs the union still has at least eleven points and each vertex
still lies in at most four four-sets, since $3\cdot5>13$.

**Six small classes.** At least two of these cost at least 512
on sixteen points. Else five have size at least 854, so either
three admit S with thirteen sites or T, or three admit pure P.
In the first case choose fixed centers. In the second, if two
triangles meet, center one there and the second at a different
vertex to kill the second pair. Center the third triangle in
the first live pair if it meets it. Otherwise use any vertex.
For three disjoint triangles all choices work. Thus only disjoint
pairs can remain. Use the three classes with the one excess
class, padding centers and removing reservations as before.
Both outcomes contradict [four repair lists](Lower-Four-Lists.md#theorem).

**Twelve sites.** On fifteen or sixteen points any twelve
five-sets can be made unstable in one cycle. Among any ten of
them two share a pair. Otherwise each vertex is in at most
three, giving at most 48 incidences instead of 50. Choose two
sets sharing a pair and repeat for the other ten sets. Prescribe
the resulting two edges, using one if equal, and the remaining
eight sites. The [cut schedule](five.md#a-general-cycle-lemma)
works, since with two initial edges the last two steps need
one and two saved crossings, and four earlier site steps
can each save one.

**Final comparisons for six and seven.** Use the same seven
large rows with the original charges and refine the two-exception
row outside a common four-set. For actual intersection size
three, two, one the lower charges are 348, 383, 403 by counting
four-sets disjoint from either exception. Use the
[exception options](triple-fifteen.md#schedules-with-at-most-one-surplus-point)
for each large class. Thus use individual sites or the
common trace if of size at least two. The individual upper
counts for the long four-set and long triple rows are 11 and
12 respectively. At four exceptions through a triple also
allow two four-sets. For at least five through a triple use
also a four-set plus a single site. These follow from the
[two-vertex cover](heavy.md#two-four-sets-suffice-above-triangle-size)
and [tail calculation](Opposite-Repairs.md#the-eleven-point-test-works-at-all-twelve-orders).

Take all multisets of $7+W-j$ rows with total charge at most
$5187-429j$, deducting a further $2(512-429)=166$ when $j=6$.
Try every split by the rules above. The [checker](lower16_paid.py)
finds a cut schedule or just twelve individual sites throughout.
The numbers of multisets closed by these tests in order are
as follows.

| $j$ | $W=5$ | $W=6$ | $W=7$ | $W=8$ |
|---|---:|---:|---:|---:|
| 6 | 3001 + 2 | 3032 + 2 | 1098 + 1 | 269 + 1 |
| 7 | 1287 + 0 | 1987 + 0 | 786 + 0 | 174 + 0 |

This rules out every fully paid assignment. When $j=5$, only
$s=3$ is left, proving both conclusions.
