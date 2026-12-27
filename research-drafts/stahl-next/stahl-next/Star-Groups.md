# Two and three full stars of diameter four

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The low flag cases for two stars

In the [weighted matching cube](Separated-Stars.md#sufficient-cube-tests)
let $A$ have two or three vertices at pairwise distances at most
four. Every star edge is marked and unflagged. Every opposite
vertex has at least one incident mark. Write $a=|A|$,
$e=e(A)$, $m$ for marks and $F$ for flags. Then
$$
                 m+\tfrac45 F\ge32+a+e/4 .                     \tag{1}
$$
This holds at both sizes with every flag count. In particular,
with two such stars and $F>0$ we have $m+F\ge35$.
The proof for three stars uses the result for two.

## Reducing the flag counts

Write $s_i,t_i,u_i=s_i-2t_i$ for marks, flags and marks
outside flags on axis $i$. If $a=2$ a violation has
$m+F\le35$ and if $a=3$ it has $m+F\le36$. Indeed
the stars use $6a-e$ unflagged marks. Their opposites
require at least $a-[e>0]$ further marks, since a single
edge can serve two only on an adjacent pair and $a\le3$.
These are unflagged because the original star edges are.
Thus
$$
                    m-2F\ge 7a-e-[e>0] .                     \tag{2}
$$
For two stars $m\ge28$ by the [28 bound](Curl-Pressure.md#result),
so $F\le7$. For three stars (2) gives $m-2F\ge18$,
so $F\le6$. These give the stated bounds on $m+F$.

We have $t_i\le4$ by the [four-flag cap](Local-Curl.md#result)
through $m=31$ and by $m+F\le36$ otherwise. The
[aligned projections](Star-Flags.md#simplifying-the-possible-solutions)
are light. A projected direction with seven flags requires
$m+F\ge36$ by the linked proof. At three stars even 36
is impossible in that calculation, since the four axes
outside the projected and projecting directions contain
at least $4\cdot3-2=10$ star marks.

### Two marks force small flag counts

In fact **$t_j\le2$ on every axis if $m\le31$**.
Use [the cap with three marks in every direction](Local-Curl.md#at-most-two-flags-when-every-direction-has-three-marks)
unless some axis $v$ has just two marks. It has no flags
because at least one mark is at a star. Project with zero
vertical bits. Let $Z$ be the two reduced vertices at the
vertical marks.

Each original transverse flag supplies at most one repaired
mark. In a group with two original flags there are already
four marks and neither can require a repair. Each new group
without original flags gives at most two repairs, requiring
both opposite vertical squares to have nonzero sums. Thus
the two reduced vertices must be at distance four or five,
and distance four permits just one such group. These
facts use the [repair table](Curl-Projection.md#the-repair-table-in-every-dimension).

Suppose the two endpoints of a vertical edge are stars.
Every new group without original flags uses their common
reduced vertex, as it needs both vertices of $Z$.
One square therefore has both original horizontal marks
and the opposite square has at least one. Each such group
adds at most one mark and loses at least one unit of price.
Write $B$ for their number and $h$ for the number of slabs
paying thirteen. By [the full-star slab bounds](Full-Star-Slabs.md#result)
the combined price is at least $28-h$ and the combined
marks at least $36+2h$. Consequently
$$
        28-h\le m-2-B,\qquad
        36+2h\le m-2+F+B\le m+(m+F)-32+h.
$$
This is impossible since $m\le31$ and $m+F\le36$.

Thus the two vertical marks at the stars are distinct
and $a=2$. Their reduced vertices have distance at most
four. There is at most one new group, so the combined
marks are at most $m-2+F+2\le35$. There must be
at least 34 by the star and ordinary slab minima.
A doubled original group would lose two repairs in the
upper bound, so every original flag groups singly. For
each transverse axis $j$ every single group needs a
vertical mark since the two opposite square sums differ.
These groups are disjoint for fixed $j$, giving $t_j\le2$.

## Further directional constraints

The [one-star inequalities](Star-Flags.md#simplifying-the-possible-solutions)
on $s_i$ and $u_i$ apply. Every axis on which the stars
have both coordinate values satisfies $u_i\le m-26$,
since both slabs pay at least thirteen. Every axis of an
edge within $A$ satisfies the stronger
[$u_i\le m-28$](Shared-Star-Axes.md#a-four-unit-saving-on-the-axis).
Always $u_i$ is at least the number of distinct star edges
in that direction.

## Finite reduction and the first four checks

Take a violation with minimal $m+F$ among those for its
fixed set $A$. No flag can be switched off, as in the
[one-star check](Star-Flags.md#simplifying-the-possible-solutions).
Every unflagged mark must uniquely serve some nonzero
square unless removing it spoils a star or an opposite
witness. This exception requires that the mark or its
opposite meets $A$. In addition, if $m+F\le34$ or
$m-1+4F/5<33$, deletion would violate the
[one-star bound](Star-Flags.md#result) at **each** surviving
star with opposite witness. In that case a possible
exception must concern the vertex chosen as origin and
at least one other star.

For given $a,F$, the largest possible $m$ in a violation
at $e$ edges is
$$
             b(e)=\lfloor(20(32+a)+5e-16F-1)/20\rfloor .
$$
Use the smallest $d\le e$ with $b(d)=b(e)$, and take
$b=b(d)$ as the mark budget. There is a vertex adjacent
to at least $d$ others since $a\le3$. Take such a vertex
as origin. Every directional bound remains necessary
with $b$ replacing $m$. The projection tests at
$u_i=b-25$ remain valid since reaching this upper bound
forces $m=b$.

Use [the group generator](star_groups.py) and the
[one-star formula](star_flags.py). The group extension
adds vertex selectors of weight at most four, selecting
exactly $a$ stars including the origin. Each selected
vertex requires all six unflagged marks and at least
one opposite mark. Selectors at distance greater than
four are incompatible. If a selected coordinate is
nonzero, its axis cannot reach $u_i=b-25$. The exceptions
to essentiality use the selectors of the stars meeting
the mark or its opposite as above.

For two stars and $F\le2$ retain the original normalization
of [the one-star formula](Star-Flags.md#finite-check).
At zero flags,
[the zero-flag star bound](Star-Zero-Flags.md#result)
requires $m\ge34$. Thus only the adjacent case needs to
be checked and the neighbor may be fixed in direction
zero. For the other two totals sort the flag counts and
normalize one flag as before, allowing any position for
the second star. The [ordered RUP checker](square_rup.cpp)
verified these four exclusions with CaDiCaL 2.1.2.

| Budget | Nonzero flag counts | Required adjacent stars | Checked inferences |
|---:|---|---:|---:|
| 34 | none | 1 | 290067 |
| 33 | 1 | 0 | 703199 |
| 32 | 2 | 0 | 418875 |
| 32 | 1,1 | 0 | 1205230 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B star_groups.py 2 --stop 4 --checker /tmp/square_rup
~~~

## Normalizing the other groups

The remaining inputs use the same formula without the
one-star normalization. Sort axes by flag count as before,
then sort ties in decreasing order by their coordinates on
the other selected stars, listing those stars by increasing
weight. This gives the shape disjunction in
`normalized_stars`. Omit shapes failing (2) or the
directional bounds above. In particular, if the sum of
directional upper bounds on $u_i$ falls below $b-2F$
at budget $b$, it falls short at every smaller budget too,
since each upper bound decreases by one per unit dropped.
The sharper bound at an internal edge is also enforced
by a guarded mark counter.

When there is a flag, take one on the first axis. Its folded
representative has weight one or two. For two stars either
one may be the origin, so take the one closer to this flag,
measuring distance after deleting the first axis and folding.
Translation swapping the two possible origins does not change
their difference vector or the ordering of coordinates.
With the first coordinate fixed, the other coordinates
of the chosen flag may be sorted with ones first within
remaining ties. The formula adds the disjunction over its
possible representatives. It also includes the
[folded flag boundary clauses](Matching-Squares.md#the-boundary-of-the-opposite-pairs).

### Completing the two-star bound

Together with the first four checks, these cover all 25
two-star cases. The checker verified 6,614,455 inferences
in total.

| $F$ | Budget | Required adjacent stars | Profiles | Checked inferences |
|---:|---:|---:|---:|---:|
| 3 | 31 | 0 | 2 | 1298988 |
| 4 | 30 | 0 | 3 | 492927 |
| 4 | 31 | 1 | 3 | 1271543 |
| 5 | 29 | 0 | 3 | 194841 |
| 5 | 30 | 1 | 3 | 483436 |
| 6 | 29 | 0 | 4 | 233462 |
| 7 | 28 | 0 | 3 | 21887 |

~~~sh
leancap-run python3 -B star_groups.py 2 --start 4 --checker /tmp/square_rup
~~~

## Further reductions for three stars

At three stars we use (1) for two stars to discard
$m+4F/5<34$. Name the three vertices $x,y,z$ so that
$d(x,y)\le d(x,z)\le d(y,z)$. Then $x$ is incident to at
least $d$ edges of $A$ in the budget test, so translate
$x$ to the origin. The disjunction now only uses shapes
in that order.

We may strengthen (2) to $m-2F\ge19$ in a violation.
Indeed equality at 18 would need $e=2$. In that case
$m=18+2F$ and $m+4F/5<35.5$ give $F\le6$ and $m\le30$.
Each internal edge uses a direction with $u_i\le m-28\le2$,
already exhausted by the two star marks in that direction.
No mark on an opposite edge could therefore cover two
opposite stars. We need at least $16+3=19$ unflagged marks,
as claimed.

An unflagged direction that splits the stars but does not
support an edge of $A$ needs at least four marks. If it
had just three, the three distinct reduced vertices at its
marks would be precisely the star positions. Vertices from
opposite slabs have reduced distance at most three. Thus
there is at most one pair at distance four and none at
distance five, giving at most one new group in the
projection. The combined repaired count would be at most
$m-3+F+2\le35$, below 36. Similarly a constant unflagged
direction needs at least four marks if no star pair has
distance four. Three marks would give no new group, hence
at most $m-3+F\le33$, below 34.

If $m+F\le34$ or $m-1+4F/5<33$, every mark outside a
flag is essential. Otherwise one can delete a mark and keep
at least one full star with its opposite witness, since a
mark and its opposite together can affect at most two
members of $A$ by the diameter condition. With positive
$F$ and $m+F\le35$, a nonessential mark must affect at
least two members, by the two-star bound. The only possible
pairs are endpoints of the mark or of its opposite.
The generator uses these restrictions with the upper
budget for $m$.

Finally the generator directly counts the unflagged marks
meeting neither $A$ nor the opposite stars. At most
$b-2F-18$ such marks are possible by (2). For a mark on
axis $i$ that uniquely serves a nonzero $i,j$ square and
is outside a flag, the other parallel edge has no flag
either. Hence a flag on one of the transverse edges or a
parallel mark on the opposite square is necessary, by
the [opposite square identity](Local-Curl.md#local-equations).
This gives the last support clauses.

### Completing the three-star bound

All 25 three-star cases passed the same ordered RUP check,
with 4,391,192 inferences.

| $F$ | Budget | Required adjacent stars | Profiles | Checked inferences |
|---:|---:|---:|---:|---:|
| 0 | 34 | 0 | 1 | 240593 |
| 0 | 35 | 1 | 1 | 210736 |
| 1 | 34 | 0 | 1 | 550234 |
| 2 | 33 | 0 | 2 | 805612 |
| 3 | 32 | 0 | 3 | 775338 |
| 3 | 33 | 2 | 3 | 337602 |
| 4 | 31 | 0 | 3 | 699630 |
| 4 | 32 | 1 | 5 | 540931 |
| 5 | 30 | 0 | 3 | 37249 |
| 5 | 31 | 1 | 3 | 193267 |

~~~sh
leancap-run python3 -B star_groups.py 3 --checker /tmp/square_rup
~~~
