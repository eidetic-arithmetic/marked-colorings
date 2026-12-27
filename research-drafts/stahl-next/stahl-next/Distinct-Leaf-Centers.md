# Joint deletions at two marked four-leaf centers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a minimum-mass first failure on sixteen points with six unit marks,
assign every maximal class of size above 936 at a maximum-degree point.
At least three **distinct** marks center large classes whose exceptions
contain a fixed four-set. The [three-pencil theorem](Three-Pencils.md#theorem)
then excludes six unit marks at sixteen.

## The joint bill

Take the [column profiles](Lower-Six-Columns.md#counting-the-assignments),
using the exclusion of marked Hilton–Milner classes. Write $j$ for the
number of small classes, $r$ for the number of large classes in excess of
the weights, and $o$ for the number of ordinary assignments. All ordinary
assignments are at distinct points. Each occupied mark has one reserved
large class. There are $13-j-r$ occupied marks and $b=j+r-7$ unpaid marks.

Refine every large class to one of the [seven exception rows](Lower-Five.md#charging-subsets-of-the-three-centers).
At each occupied mark record the multiset of rows assigned there. Use at
most two marked groups with a four-leaf row. Each ordinary class is its
own group. There are at most three surplus assignments. If $r=3$, the
[three excess points are distinct and $j\le6$](Trace-Completion.md#consequences-at-five-and-six-units).
Thus a marked group has at most three classes, and at most two if $r=3$.

Delete any $i$ distinct excess points and all their assigned classes.
Write $m=16-i$, and let $l$ be the number of deleted classes and $h$ the
number of marked points deleted. For a deleted row whose allowance is $a$
individual sites and $q$ four-set extensions, count at most $a+(m-4)q$
deficits. The remaining classes' summed charges are at most
$$
(7-l+h)\binom{m-1}{4}-\binom{m}{5}+\sum_{\rm dropped}(a+(m-4)q).
$$
This follows by summing actual demand and cancelling the surviving
weights. It applies even if a point carried two surplus assignments.
Use the published lower charges for all retained classes and the
[additional small-class costs](Lower-Units.md#original-and-projected-bills).
Those lower bounds on proper projections apply to any subset of excess
points. For $r=3$ the thresholds 839, 671, 516, and 389 also follow from
[the selection count on unpaid points](Trace-Completion.md#one-more-center-with-arbitrarily-many-unpaid-units).
For $j=5$ charge 428 extra on the original ground if at least four large
lists have length at least three, and 468 otherwise. In the latter case
there must be [two small classes of size at most 799](Lower-Mass-Eight.md#a-general-five-class-obstruction).
This avoids counting the same surplus cost on a long large list twice.

Run `python3 -B distinct_leaf_centers.py`. The [enumeration](distinct_leaf_centers.py)
first partitions the marked assignments into groups, refines the rows and
checks all subsets of excess points. Permuting groups of the same type
or permuting classes within a group gives the same bills. All of the
remaining placements use exactly two marked four-leaf centers.

| $j$ | $r$ | $o$ | Placements | Maximum original room after the extra charges |
|---:|---:|---:|---:|---:|
| 5 | 3 | 0 | 1 | 14 |
| 5 | 3 | 1 | 18 | 153 |
| 6 | 2 | 0 | 1 | 15 |
| 7 | 2 | 0 | 1 | 17 |
| 8 | 2 | 0 | 1 | 19 |
| 9 | 2 | 0 | 1 | 21 |
| 9 | 2 | 1 | 4 | 104 |

The comparison in the next two sections uses the [same payment rule](Trace-Completion.md#the-order-of-selection).
Always delete the old excess points, then choose additional small classes
and delete their centers. Any chosen unpaid center consumes one chosen
class. An exact total of $4-r$ extra assignments beyond the reservations
pays for a four-point deletion after padding with ordinary points. At most
four positive repair lists remain after exchanges. We use the
[matching tests](mixed-lists.md#theorem) with no more than nine retained
entries. A class of type P below is centered at a vertex of its triangle,
leaving the opposite pair. Deleting a point of a prescribed trace destroys
all its extensions.

## Five small classes

There is one unpaid mark $d$.

If there is an ordinary excess, delete all three excess centers and
their assigned classes. At thirteen points the extra room is at most 22.
The five small class caps are 413 for one class and 389 for the other
four. Falling below 378 costs at least 36 in the first cap and at least
12 in each of the other caps, so at least four classes have size at least
378 on this projection. Each has a description from the
[wide-thirteen theorem](wide-thirteen.md#theorem).

Any of these classes offering a paid center finishes the four-point
deletion. The special list uses a pair and at most two outliers. The other
positive restrictions have at most four sites or use a four-set and at
most one outlier. With $q$ such four-sets use at most $14-3q$ individual
sites. This fits the one-pair row for $0\le q\le3$. In particular no
triangle description is possible, since a triangle offers a paid center.
All four classes therefore have fixed centers at $d$, and each has at
most 37 exceptions. Delete $d$ from the thirteen-point ground, keeping
all classes then present. At twelve points the four classes charge at
least $4(330-37)=1172$. If $w$ weight remains, there are $5+w$ classes.
The charge room is at most $5\cdot330-792+60=918$, since at most six
previously deleted lists contribute at most ten sites each on thirteen
points. This is a contradiction.

If there is no ordinary excess, all eight large lists have exactly two
exceptions. On the original ground the total extra small-class cost
is at most $468+14=482$, with two classes of size at most 799. At least
one small class has size at least 840, since otherwise the extra cost is
at least $5\cdot97+80=565$. At least two have size at least 830, since
otherwise the extra cost is at least $2\cdot137+2\cdot107=488$.

The class reaching 840 has a fixed S, T or Q description at $d$. A P
triangle would offer a paid vertex, and any paid description would finish
the deletion on its own by the
[one-choice comparison](Trace-Completion.md#one-more-center-with-arbitrarily-many-unpaid-units).
The other class reaching 830 has the [size-gap description](Lower-Five.md#the-size-gap),
either at most 22 exceptions or a pair containing all but two. If it
offers a paid center it works alone, with at most six more individual
sites from the other positive restrictions. Otherwise center both at
$d$. The bills for 22 sites beside S, T, Q respectively are 37 individual
sites, a triple and 28 sites, or two four-sets and 26 sites. The bills
for the pair beside S, T, Q are a pair and 17 sites, a pair and a triple
and eight sites, or a pair and two four-sets and six sites. Each bill fits
the matching table.

## Six small classes

There are two marked excess points, each with two short four-leaf lists.
The other three occupied marks each have one large class with exactly
two exceptions. There is one unpaid mark $d$. The original extra small
bill is at most $386+15=401$, including a cost of at least 137 for one
size at most 799. At least two classes reach 854 because four further
failures there would cost $137+4\cdot83=469$. At least three classes
reach 840. If exactly two reach 854, at least four reach 840, since
otherwise the other four would cost at least $137+2\cdot97+83=414$.

Call a description at 854 standard. It is S with at most thirteen sites,
T with a triple and two outliers, or a pure P triangle. Any additional
description at 840 can be S with at most eleven sites, T, Q with two
four-set bases, or P with one outlier. These are the
[two size tests](Lower-Paid.md#two-more-size-tests).

Two candidates with paid choices suffice unless they are both P and
their triangles meet exactly at $d$. For two P triangles with empty
intersection choose any paid vertices. For a paid intersection use it
for one center and use a different paid vertex in the second triangle,
killing the second prescription. Triangles meeting in two points have a
paid intersection. For a fixed choice and a P triangle, a surviving
P pair can always be hit alongside the fixed triple, and the other fixed
descriptions are handled by the mixed table. Two fixed choices also fit
the table. All these uses have at most two positive large lists, each
of length at most two.

We can finish the selection as follows.

* Given three standard descriptions, use two compatible paid choices if
  possible. If at most one offers a paid choice, the other two are fixed
  at $d$ and we can use all three. If the remaining candidate is P, its
  center can be freely chosen, including $d$. Prescribe an edge of its
  original triangle together with the fixed triples before choosing its
  center; any three triples have a simultaneous hit. If two candidates
  offer incompatible paid choices and the third is fixed at $d$, take
  one of the triangles at $d$ and one at a paid vertex. The latter
  prescription vanishes. If all three paid choices are incompatible, all
  three triangles meet pairwise just at $d$. Center all three there and
  hit their disjoint opposite pairs.
* Given two standard descriptions and a fixed S, T or Q at 840, use
  the same selection. A Q contributes two pencil bases, but imposes no
  prescribed edge. Any one P together with two fixed choices at $d$ can
  still be oriented freely. With two P choices and a fixed choice at $d$,
  the selection again destroys one P prescription.
* In the remaining case there are two additional P descriptions. If any
  paid pair is compatible, use it. If a standard choice offers a paid
  center it must be another triangle, so three triangles meet pairwise
  just at $d$. Center them there. Otherwise choose one fixed standard at
  $d$ and use the two additional triangles, one at $d$ and one at a paid
  vertex. At most one of their opposite pairs survives.

For standard lists, when four restrictions are positive use the
[sharper four-list theorem](Lower-Four-Lists.md#theorem), since the live
P pairs are disjoint. With at most three positive restrictions hit the
selected traces as above and use the mixed table for the S lists and
any outliers. With one Q and three special choices there is at most one
further positive list, of size at most two. Beside the two pencil bases
there are at most 28 individual sites with two S, at most 17 with one
triple, at most 15 with a pair, and at most six with two traces. These are
within the corresponding mixed rows. With the additional triangles in
the last case the outliers cost at most two, and a fixed S contributes
at most thirteen. The mixed rows again suffice. This closes $j=6$.

## Matching two further excesses

The remaining placements have $r=2$. The [875-member test](trace-audit/Trace-Audit.tex)
in the common eligibility section gives a pure P triangle or a fixed T
with at most two outliers. Each failure costs 62 above the size-936
allowance, and one costs at least 137 by the [799 bound](Lower-Eight-Hundred.md#theorem).
For $j=7,8,9$ the original extra budgets in the preceding table are at
most 320, 239, and 241 respectively. There are consequently at least
$4,6,7$ eligible choices at debts $b=2,3,4$ respectively.

For a system of eligible classes record the triangle of each P and the
prescribed triple of each T. If some $b+2$ recorded triples can be hit by
matching edges, orient each P at the vertex opposite its witness edge.
Even if all $b$ debts are used, these choices supply at least two excesses.
Use two of the excesses and the necessary reservations, costing at most
two new points and at most four eligible classes. Subsequent center
removal can only destroy prescriptions. More generally, an orientation
of some $b+2$ triples suffices if every subcollection of at most four
has matchable surviving traces after deleting its flexible centers.
A subcollection of fixed traces alone is sufficient without the
matching test. At four positive lists use the
[four-list theorem](Lower-Four-Lists.md#theorem), and at three or fewer
hit the triples together.

The [selection checker](distinct_leaf_centers.py) uses exactly these
reductions before trying the remaining debt placements directly. It
adjoins triples modulo permuting the points with the same incidences
in previous triples. It identifies isomorphic multisets by sorting the
incidence columns and minimizing over row orders within the same
vertex-degree signature, using the [trace-audit routines](trace-audit/selection.py).
The resulting key determines an actual isomorphism. Once a matchable
$b+2$-subcollection is present, all extensions already suffice, so the
next stage discards them. For each remaining system try all nonempty
sets of flexible rows. The all-fixed case needs only the count of
available choices and the four-list result.

After testing fixed orientations, place the unpaid labels on all
subsets of the support and then on fresh points. Fixed centers are
recorded as unpaid labels or formal paid labels. A formal paid label
costs one point per occurrence. Ignoring any additional intersections
or coincidences at actual paid centers only makes selection harder.

The seven-choice replay first tries selection from the geometry of
the flexible rows alone. If no live pair remains, the fixed triples
work independently of their placement. With one live pair and at most
one fixed triple, equal or disjoint edges hit both. With no fixed
choice, the live pairs are tested for a matching. Any unverified setup
is passed to the full geometric test. Debt points outside the flexible
support are interchangeable in this first test.

For the direct test choose at most two points $X$ and a subset of
fixed rows to use. Every triangle touching $X$ offers a center there.
A triangle touching $X$ twice has no surviving pair. Try keeping a
maximum number of the other pairs that can be hit together with the
surviving fixed triples. An option succeeds if all its chosen unpaid
fixed centers are in $X$, the paid fixed centers fit in the remaining
$2-|X|$ places, and the selected count is at least $2+b(X)$, where
$b(X)$ counts unpaid labels in $X$. Trim the count to equality while
retaining $X$ and the witnesses for the lists still used. Including
all old excess points and padding completes a four-point deletion.
If all four surviving lists are special, a simultaneous hit leaves at
most eight outliers. Otherwise apply the
[uniform matching completion](Trace-Completion.md#a-uniform-completion-lemma).

Run `../../../tools/lean/leancap/leancap.sh --run python3 -B distinct_leaf_centers.py --selection 7 8 9`
from this directory. The four-choice test has seven unmatched triple
systems and 22 decorated systems after orientation. The six-choice
test has 176 unmatched triple systems and 696 decorated systems.
The seven-choice test has 7,886 unmatched triple systems and 752
decorated systems after the two initial filters. Every remaining
debt and fixed-center placement admits the direct selection.

## Five units with three excesses and one ordinary assignment

At five marks there are
[no marked Hilton–Milner or four-leaf classes](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
The ordinary large assignments are still distinct. When $j=5$, all three
excess assignments have distinct points by the
[unpaid-unit theorem](Lower-Paid.md#theorem). For $j\ge6$, deleting a
repeated ordinary point and two classes allows at most $3003-1001+24$
charge on fifteen points. The remaining bill is at least
$270j+125(10-j)\ge2120$. This also excludes a pair at an ordinary
center with any more assignments.

Use the same joint bills with twelve classes. At $r=3$ there are four
small-class failures even at $j=7$ and the three excess points are
distinct, by [trace completion](Trace-Completion.md#consequences-at-five-and-six-units).
At $j=7$ exactly one excess point is ordinary. Run
`python3 -B distinct_leaf_centers.py --five`. For $r=3$ and one ordinary
assignment, the thirteen-point slack above the original caps 389 on four
small classes and 413 on the others is at most 41 at $j=7$, and at most
68 at $j=6$. Both cases use two repeated marked centers. Delete the three
excess centers and all five classes assigned there.

A small class with size at least 390 has a pure P triangle or a fixed
T description with at most two outliers by the
[thirteen-point eligibility test](trace-audit/Trace-Audit.tex). Call these
the 390 choices. A class reaching 378 has a fixed pair with at most two
outliers and at most 37 exceptions, or a P triangle with at most one
outlier, by [the wide-thirteen theorem](wide-thirteen.md#theorem). For
classes reaching 369 we can instead use a fixed center with at most
120 exceptions, described by a pair with at most one outlier, at most
thirteen arbitrary sites, or two four-set bases, by
[the size-369 theorem](size-369.md#theorem).

Any 369 or 378 offering a paid center can supply the final excess by
itself. Beside its prescribed traces there are at most three other
positive lists, each with at most four sites or a four-set and one
outlier. The P, no-trace, and pencil rows of the
[mixed table](mixed-lists.md#theorem) suffice. A 369 or 378 can also
supply the excess together with a 390 fixed T at the same unpaid center.
With two specials there are at most two other positive repair lists.
If $q$ of them are four-set pencils, add at most $8-3q$ individual sites.
The pair, site and two-pencil alternatives fit the PT or T rows. Two
390 triangles on the same three unpaid marks also work, using the same
opposite pair. Two fixed T choices at the same mark work by the TT row.

At $j=7$ there are three debt points and at least two 390 choices, since
losing even two of the 413 caps to 389 costs 48. If a 390 choice is P,
its triangle must comprise the three debt points. Center it at the center
of a 390 T, or use it together with a second 390 P, contradicting the
matching test. Thus the 390 choices are fixed T at distinct debts. If
there are three, every fourth class reaching 378 gives the contradiction.
At least four reach 378, since each of the three larger caps costs 36 to
fall below it and each of the four others costs 12. If there are exactly
two 390 choices, a 413 cap costs at least 24. If that class falls below
378 it costs 36 and all four cap-389 classes reach 378. Otherwise at
most one of those four misses 378. Thus at least six reach 378. Other
than the two T classes, all must be fixed at the third debt point. A
triangle would offer one of the two T centers. Now delete the third debt
point, without removing more classes. With $w$ residual weight, the
remaining $5+w$ colors allow total twelve-point charge at most
$5\cdot330-792+50=908$, even counting ten deficits for each old large
class. Four small classes with at most 37 exceptions at the deleted point
cost at least $4(330-37)=1172$, a contradiction.

At $j=6$ there are two debt points, so every 378 triangle would offer a
paid center. The 390 choices must be fixed T at different debts. With
none, both cap-413 classes lose at least 24; at most one of the six caps
falls below 378 within the budget 68. Three 378 choices then have the
same fixed debt. With two 390 choices, some further class reaches 369,
since four failures would cost at least $4\cdot21=84$. The further class
must share a T center or have a paid center. With exactly one 390 choice,
at least four classes reach 369 and at least three reach 378. Indeed
there is a lost cap of at least 24; three failures at 369 would cost at
least $24+3\cdot21$ if separate, or $45+2\cdot21$ if overlapping the
failed cap. Four failures at 378 would cost at least $24+4\cdot12$ or
$36+3\cdot12$ respectively. Hence at least three choices are fixed at
the other debt, including two reaching 378. Delete that debt without
removing more colors. Two of the small classes cost at least 293 each,
a third at least $330-120=210$, the other three small classes at least
36 each by [projection](projection.md#theorem), and the retained large
class at least 27. The latter holds for any non-four-leaf, non-Hilton–Milner
large class at order twelve by the
[restriction charge](paid-centers.md#charges-on-any-smaller-ground).
The sum is 931, above the same allowance 908. The no-390 case, with
three short lists at one debt, gives an even larger bill.

## Five units with two ordinary excesses

With $j=5,r=3$, the full thirteen-point slack is at most 23. At least
four small classes reach 378, with choices as above. There is one debt.
A paid choice would finish the deletion, so all four are fixed at that
point and cost at least $4(330-37)$ on deleting it, above $858+50$.

With $r=2$ and $j=7,8$ delete the two ordinary excesses. The
fourteen-point slack is at most one and nine respectively. The
[failure bounds](Lower-Units.md#original-and-projected-bills) cap three
and two small classes respectively at 516. The other four and six
respectively must reach 517, since an additional failure costs 42.
The [517 test](wide-fourteen.md#theorem) gives P or T. On this projection
the same matching selection already checked for debts two and three
completes the deletion.

At $j=6,r=3$ with no ordinary assignment, the bill leaves twelve
placements. Six have at most 16 original slack beyond 428. In these six,
at least two classes reach 840 and a third reaches 830. Five failures
at 840 would cost $5\cdot97+40=525$, and four failures at 830 would cost
$4\cdot107+40=468$, both greater than 444. The two 840 choices must
be fixed at the two distinct debts by the
[one-more-center theorem](Trace-Completion.md#one-more-center-with-arbitrarily-many-unpaid-units).
A third choice from the 830 size-gap description either works alone at a
paid point or uses one of these fixed choices to pay its center. The
mixed bills are exactly those in the no-ordinary case of
[the five-small-class argument](#five-small-classes). This excludes six
of the twelve placements.

The same selection also excludes $j=9,r=2$. There is at least one
ordinary excess. If there are two, the residual extra room at fourteen
is at most 59 and at least eight classes reach 517. If there is one,
delete it first. The extra room at fifteen is at most 155 and at least
seven classes reach 672. The [fifteen-point test](wide-fifteen.md#theorem)
also gives P or T. Both projections give at least seven candidates for
debt four, and all original excess centers still enter the final deletion.
