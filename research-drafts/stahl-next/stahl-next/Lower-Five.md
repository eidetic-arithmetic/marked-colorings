# Five small classes at sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) at order
sixteen, **at least five classes have size at most 936**. Use
maximal classes. By [the weight restrictions](Lower-Cores.md#two-deleted-marks)
the total mass $W$ is five through eight, on at least five
points with at most one double.

Two ingredients also apply separately. On sixteen points any
intersecting family of at least 830 five-sets admits a center
with at most 22 exceptions, or with a pair in all but at most
two of the exceptions. On thirteen points any two triples and
seven four-sets can all be made unstable in the same cyclic order.

## The size gap

Take $f\ge830$ members and let $g$ count those missing a point
of maximum degree. The [shadow bound](thirteen.md#excluding-high-diversity)
gives $K(g,10,4)\le g+535$. For $23\le g\le287$ apply
[the two-point test](thirteen.md#forcing-two-or-three-frequent-points)
with the slopes of [fourteen points](wide_fourteen.py).
Two points occur at least $g-1$ times each in the exceptions,
as required.

At $g\ge288$ the shadow bound implies maximum degree at most
$1365-K(g,10,4)\le431$. Now **every degree is at least $f-671$**.
Indeed if deleting a point leaves at least 672 members, the
[fifteen-point theorem](wide-fifteen.md#theorem) gives maximum
degree at least $672-55$ or at least $2\cdot672/3$ for a triangle.
Both exceed 431. Thus with $\mu=5f/16$,
[degree variance](Sixteen-Triangles.md#large-small-classes)
would require
$$
 \frac{1001}{182}(490f^2/4368-28f)
                 \le16(431-\mu)(\mu-f+671).
$$
This fails throughout. The shadow and variance comparisons are
in [lower16_five.py](lower16_five.py).

## Nine prescriptions on thirteen points

A prescription is hit by an edge inside it. We build a linear
forest hitting both triples and all seven four-sets. Its paths
can be completed to a cycle. Use the [cut lemma](five.md#a-general-cycle-lemma).
At a step with $b$ earlier edges, a $k$-set can be hit if the
number of those edges crossing its cut is at most $2k-3$.
For $b<2k-4$ we can also avoid crossing one specified future
cut. A prescription already hit needs no further edge and its
step saves a crossing for every later prescription.

**If two prescriptions share an edge**, assign it to both.
Thus we have a pair $P$, two triples and five four-sets,
shrinking some four-sets to triples if necessary. Use that
order with indices zero through seven. Only the final two
four-sets need crossings saved, one and two respectively. The
first triple and the first four-set can each save one by
the cut lemma, so a four-set disjoint from $P$ suffices by
putting it last.

If $P$ hits another prescription, skip it. With seven steps
a single saving at the last four-set suffices. Likewise if
one triple shares an edge with another triple or four-set, use
that edge after $P$. The two edges form a linear forest, and
a four-set at step two or three can save the one crossing
needed for the last.

Assume then that each four-set meets $P$ once and meets each
triple at most once. If one triple admits an edge disjoint from $P$
and avoiding a four-set, use it first after $P$. Put the
spared four-set at index six. After two disjoint edges the
second triple can avoid any cut. Indeed if unhit its three
points are free endpoints or isolated points in different
components. Thus the second triple and first four-set can save
the two crossings at the last step.

Otherwise a triple meets $P$ at a point $x$, since a triple
disjoint from $P$ could avoid any cut. Every four-set splits
the other two points of the triple and thus avoids $x$. Choose
the edge from $x$ to the less frequent of the other two points.
This spares at least two four-sets, which we put last. The
first four-set can save the remaining crossing at the last.

**Suppose now no two prescriptions share an edge.** We claim
we can hit the two triples and three of the four-sets by five
disjoint edges. Any two or three prescriptions have union of
size at least twice their number, by counting intersections.
The same holds for four, since $3+3+4+4-6=8$. By Hall's
theorem with two representatives per set, it suffices to
choose three four-sets bringing the union to at least ten.

All nine sets together use at least eleven points, since they
account for $2\cdot3+7\cdot6=48$ distinct pairs. Let $u=5$ or
$6$ be the union size of the two triples. Each four-set has
at least two points outside this union. We need three outside
parts together using at least $10-u$ points. If any part has
size at least three, take it and any other, obtaining four
points or more, then add a new point if needed. Otherwise the
seven parts are distinct pairs. Two are disjoint since seven
intersecting pairs would form a star, while no vertex lies in
more than four of the four-sets on thirteen points. Again add
a new point if needed. This proves the claim.

Write $A,B,C,D$ for the remaining four-sets. Starting with
the five disjoint edges, hit $A$ by any two points outside
$C\cup D$, skipping this if already hit. Then hit $B$ off $D$.
Indeed at most one point of $B$ is now internal to a path,
so at least two points off $D$ still have degree at most one.
If there are just two, $B$ contains an internal point. Having
them in the same path would already hit $B$, since the only
path with an internal point has length at most three. With
three available points choose two in different paths.

A four-set has at most four crossings from the original matching.
Thus $C$ has at most five crossings now, and $D$ has at most
five even after hitting $C$. This finishes the cycle proof.

## Testing a fourth center

Call a class large if its size exceeds 936 and small otherwise.
At a maximum-degree center each large class has at most nine
exceptions on any twelve points off the center. When there
are more than four, all but at most one use a fixed four-set by
[the tail calculation](Opposite-Repairs.md#the-eleven-point-test-works-at-all-twelve-orders).
Assign these centers. We have at least four small classes and
at most three assignments in excess of the weights by
[the repair-list theorem](Lower-Four-Lists.md#consequences-for-short-lists-and-centers).

Suppose there are exactly four small classes. Then $3+W$ large
classes pay every weight, with three assignments left over.
On any projection obtained by deleting a subset of the three
excess centers, the [one-family test](Opposite-Repairs.md#testing-one-exceptional-family-at-sixteen)
bounds each small class. We strengthen its original cap to
obtain the following table.

| Points | 16 | 15 | 14 | 13 |
|---|---:|---:|---:|---:|
| Upper size | 829 | 671 | 516 | 374 |
| Lower charge | 536 | 330 | 199 | 121 |

To see the improvement, suppose an original small class has
size at least 830. Delete the three excess centers and the
center given by the size gap, padding with ordinary points
to four. For deleted weight $h$ use as repair lists the special
class, the three excess classes and all $h$ reservations there.
By [the core bound](Lower-Cores.md#theorem) we need at most
four positive lists, obtained by returning lists in place of
empty retained classes. Without the special list the total of
at most 36 sites contradicts [44 losses](Matching-44.md#theorem).
Otherwise among up to three other lists let $q$ use a four-set
plus one outlier. The individual site count is at most
$22+12-3q$, or at most $2+12-3q$ beside the pair. For
$q=0,1,2,3$ these fit the [mixed matching table](mixed-lists.md#theorem),
contradicting [ten losses](ten-losses.md#theorem).

The same caps hold if there are fewer than three distinct
excess centers and we pad their set to two or three points by
ordinary points. In all four orders the proofs only require
that the eventual four deleted points include the projection
deletions.

**All three excess centers are distinct.** Otherwise delete
two points covering the three centers, padding as needed,
together with the three classes and the reservations there.
There are at most six deleted classes, since the two points
have weight at most three. On fourteen points of remaining
weight $w\ge2$ there are $4+w$ classes left. Each deleted class
allows at most eleven exceptions by
[the projection bound](paid-centers.md#charges-on-any-smaller-ground).
The total shortfall of the retained classes from the star
size 715 is therefore at most
$$
                 4\cdot715-\binom{14}5+6\cdot11=924.
$$
The four small classes cost at least $4\cdot199$ and the
remaining $w$ large classes cost at least $69w$, too much.

## Charging subsets of the three centers

Use the [large-class prices](paid-centers.md#charges-on-any-smaller-ground)
and [the two extra charges](triple-mass.md#two-further-charges-under-restriction).
The four numerical charge columns bound the charge from below
on each ground retaining the center. The last two cover the
losses when replacing that class by a star, by $a$ sites and
$q$ four-sets. The first column refers to the original exceptions.

| Exceptions | 16 | 15 | 14 | 13 | $a$ | $q$ |
|---|---:|---:|---:|---:|---:|---:|
| One, HM | 209 | 125 | 69 | 34 | 1 | 0 |
| Two through a four-set | 292 | 180 | 103 | 53 | 2 | 0 |
| More through a four-set | 319 | 200 | 117 | 62 | 0 | 1 |
| Two others | 348 | 215 | 123 | 63 | 2 | 0 |
| Three others | 375 | 235 | 137 | 72 | 3 | 0 |
| Four others | 402 | 255 | 151 | 81 | 4 | 0 |
| More others | 402 | 255 | 151 | 81 | 1 | 1 |

Replacing all large classes by stars and deleting the three
excess points leaves ordinary demand for the four small classes
on thirteen points, up to the losses in the table. Thus the
totals satisfy $a+3q\ge27$ and $\ge28$ if $q>0$, by
[the cycle bound](cycle-cover.md#theorem).

Also delete just $i=0,1,2,3$ excess points and the large classes
centered there. Sum the charge minima in both tables on the
remaining $m=16-i$ points for **all retained classes**. They
must fit the budget
$$
             (m-9)\binom{m-1}4-\binom m5+a_I+(m-4)q_I ,
$$
where the two loss terms now use just the deleted classes.
Indeed the number retained is $m-9$ above remaining weight,
whose contribution to total demand cancels.

Run `leancap-run python3 -B lower16_five.py` with Python 3.10
or later. The [checker](lower16_five.py) takes multisets of
$W+3$ large rows. Impose the original and ordinary budgets
above. At support five allow at most three classes from the
first three rows, all necessarily ordinary-centered by
[the unit exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark)
and [repair at the double](repair.md#exceptions-through-a-common-trace).

Choose three unordered groups of size one, two or three for
the excess points of weight zero, one or two respectively.
Keep at most the available number of doubles, each using
only the last four rows. If a double remains outside the
groups reserve at least two such rows there. At support five
exclude the first three rows at every marked center as above.
Apply the projected budget at every nonempty subset of the
three groups.

| Weight | Double | Multisets | Placements |
|---|---:|---:|---:|
| 5 | 0 | 82 | 0 |
| 6 | 0 | 15 | 214 |
| 6 | 1 | 1 | 0 |
| 7 or 8 | 0 or 1 | 0 | 0 |

All surviving cases have six unit marks. In every placement
with an HM class all HM centers are marked. In five placements
there are at least three HM classes, requiring at least two
marked centers since the excesses are distinct. This contradicts
[the six-point bound](two-hm.md#theorem). In another 123 the
first three rows account for at least six classes including
an HM. Hence at least three distinct marks center such classes.
This contradicts [moving the HM center](moving-hm.md#theorem).

In the last 86 placements, at least seven of the nine large
classes have all exceptions through a four-set, and every
other class among the nine has at least three exceptions.
These use a common triple by
[the sixteen-point classification](heavy.md#two-four-sets-suffice-above-triangle-size).
Thus on deleting the three excess points, the losses from
star replacement lie in the extensions of seven four-sets
and two triples. A vanished trace needs no prescription,
and an additional four-set can be shrunk to a triple.
Use the cycle proved above. All stable five-sets receive
ordinary coverage by four colors, contradicting Schrijver's
theorem at thirteen. This proves the result.
