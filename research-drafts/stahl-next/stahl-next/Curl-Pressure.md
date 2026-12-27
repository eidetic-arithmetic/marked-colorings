# Excluding twenty-seven marks on the six-cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube, **$b_6\ge28$**. The proof uses the five-cube
[price bound](Flag-Price.md#the-five-dimensional-price) and
[price equality and width](Flag-Equality.md).
Consequently an odd disjoint graph on five-sets of twelve points
in the four-face kernel requires **at least 118 vertices**, by
applying [the exact progression](Cycle-Cover.md#the-exact-progression)
at $N(12+16)=52+66$.

Suppose there are $m=27$ marks, as smaller cases are excluded by
[the parity bound](Curl-Parity.md#result). We first treat the
case where every direction has at least three marks. Write $s_i,t_i,u_i=s_i-2t_i$
for the number of marks, flags and marks outside flags in direction
$i$. Set $T=\sum_i t_i$ and $U=\sum_i u_i$.

## Light projections and directional profiles

All projections are light, meaning each projected direction has
at most six flags. To see this use the
[boundary accounting at 26 marks](Curl-Parity.md#all-projections-can-use-the-five-cube-price)
with the new total 27. The original flag counts are still at most
five, since six flags need an even boundary of at least 16. When
$t_j=5$ the budget outside its boundary is at most two and supplies
at most one new flag. When $t_j=4$, a potentially heavy group
count still forces the four-cycle, for which the two cycle axes
give at most five projected flags. A projection outside those axes
would force at least 30 marks by the same boundary counts.
When $t_j=3$, a heavy projection still forces the two-edge path
and an axis outside it. The mark counts there would be at least
eleven in the projecting axis, six in $j$, and three in each
remaining direction, totaling 29.

For a source axis with at most two flags a heavy projection needs
at least twelve marks in the projecting direction, again by the
[boundary accounting](Curl-Parity.md#all-projections-can-use-the-five-cube-price).
With every $s_i\ge3$ this forces exactly twelve marks in that
direction and three in all others. Its source can then have at
most one flag. A source with one flag needs six new flags using
twelve vertical marks in nonboundary groups, plus one vertical
mark in its boundary group. A source with no flag needs fourteen
vertical marks. Thus neither can give a heavy projection.

The [price inequalities](Flag-Price.md#orienting-the-flags)
give $u_i\le3$. A direction with five flags has boundary at
least 15 and its price contribution is at least five, so the
total original price is at least 20 and $T\le7$. Then at least
three transverse axes have no flags. Each has three marks and
projects at price exactly twelve in each slab, forcing all
transverse flag counts even. This contradicts the five flags.

We can therefore drop the five-cycle term from the orientation
bound. For each axis $i$ put $\epsilon_i=1$ if any transverse
flag count is odd and zero otherwise. The combined projected
price is at least $24+\epsilon_i$, by
[transferring parity](Flag-Equality.md#transferring-parity-back-to-six-dimensions)
when it is exactly 24. Thus every profile obeys
$$
  27-s_i+\min\bigl(2t_i,\lfloor(U-u_i)/2\rfloor\bigr)
      \ge24+\epsilon_i.                                      \tag{1}
$$

There are 19 unordered profiles satisfying (1), $s_i\ge3$,
$0\le t_i\le4$, $0\le u_i\le3$ and $\sum_i s_i=27$.
Twelve have a flag-free direction. Among those twelve, five
have $T=6$, six have $T=8$, and one has $T=10$. The
$T=8$ profiles all have at least two flag-free directions.
The $T=10$ profile has one flag-free direction and every
other direction has $(t_i,u_i)=(2,0)$ or $(2,1)$.
The other seven profiles are listed below in the proof.

The count is a direct enumeration of pairs:
~~~python
from itertools import combinations_with_replacement

pairs = [(t, u) for t in range(5) for u in range(4) if 2*t + u >= 3]
profiles = []
for p in combinations_with_replacement(pairs, 6):
    if sum(2*t + u for t, u in p) != 27:
        continue
    U = sum(u for t, u in p)
    odd = sum(t % 2 for t, u in p)
    if all(27 - 2*t - u + min(2*t, (U - u)//2) >= 24 + (odd > t % 2)
           for t, u in p):
        profiles.append(p)
~~~

## Profiles with a flag-free direction

In a flag-free direction $v$, we have $s_v=u_v=3$. Project with
zero vertical bits. Neither slab can have price below twelve,
and the combined price is at most $27-3=24$. Both prices are
twelve and all original transverse flag counts are even.

For a fixed transverse direction $j$ the groups partition
the three marked vertices of the reduced cube before folding.
A group disjoint from them cannot have an original flag:
a single flag forces $A\ne B'$, and keeping two flags in
such a group would lower the combined price. A group meeting
just one marked reduced vertex can have at most one original
flag, since two flags without $A=B'=1$ would lower the price.
A group with two original flags must meet two distinct marked
reduced vertices, one on each of its two antipodal edges, and
both flags must disappear on projection.
These statements use that no group increases the price with
zero vertical bits, as a new flag on each side would need
at least two original marks.

In particular $t_j\le3$, hence $t_j\le2$ by evenness. There
is at most one group in direction $j$ that meets a marked
vertex on each of its two antipodal edges. If it creates two
flags, one per slab, the third marked vertex can supply at
most one original flag elsewhere in direction $j$. Evenness
of the original count would force that count to be zero. Then each slab would have exactly one
$j$-flag, contradicting its price equality. Thus no new
two-flag group occurs. The total number of projected flags
is at most $T$, so combined projected marks is at most
$24+T$. This rules out $T=6$.

For $T=8$, both slabs have exactly 16 marks and price twelve.
A second flag-free direction has exactly three original marks
which are retained in these slabs and never repaired. At least
one slab has one to three marks in that direction, contrary
to the [width bound](Flag-Equality.md#four-marks-on-each-live-axis).

For $T=10$, combined projected marks are at most 34 and both
prices are twelve, so one slab has 16 marks since both counts
are even. The other slab has a flagged axis $j$, since it has
at least 16 marks. In that axis both projected flags must be
in the other slab and in distinct groups: they are the two
original flags, and every projected flag count is even.
A flag group in the other slab still has an original mark in
the 16-mark slab. The two groups supply two such marks,
and there is at most one further original mark beyond the
original pair flags. The 16-mark slab has no repair in
direction $j$, so it has two or three marks there, again
contrary to the width bound.

## Profiles with flags in every direction

For a direction with one flag and two marks outside it,
projecting requires an increase of at least two in the
combined price as long as some transverse flag count is odd.
An eligible group here means a boundary group that can incur
a positive price increase for one choice of the flag's end.
It has just one original horizontal mark and has both new
pair bits equal to one for one choice. The five groups at
the flag give at most five such opportunities.

Suppose there is also a transverse direction with an even
flag count. Then all five groups must be eligible. With
fewer than four groups one choice costs at most one. With
four, both choices must cost two, giving combined price at
most 25 in both choices. One slab has price twelve in each
choice. Flipping the chosen end toggles the five groups at
the folded flag vertex in both projected slabs, so every
projected transverse flag parity changes. The price-twelve
slab must therefore exchange sides, which by the groupwise
parity identity would require every original transverse
flag count to be odd.

Thus such a single flag has no adjacent folded flagged edge
in any transverse direction: that would put at least two
horizontal marks in its group. It also needs an isolated
horizontal mark in every transverse direction. The single
flags of these directions are pairwise disjoint as edges of
the folded six-cube. If a transverse axis has just one mark
outside flags, that edge cannot supply three such stars,
since it meets at most two disjoint flagged edges.

The seven profiles with flags in every direction are as
follows. In the table $(t,u)^a$ denotes $a$ axes of that type.

| Profile | Consequence |
|---|---|
| $(1,1),(1,2)^3,(2,2)^2$ | One singleton would have to meet three disjoint flags. |
| $(1,1),(1,2),(2,1)^4$ | Considered below. |
| $(1,2)^5,(3,1)$ | Considered below. |
| $(1,2)^4,(2,1),(2,2)$ | One singleton would have to meet four disjoint flags. |
| $(1,2)^4,(2,1),(3,0)$ | The last axis has no singleton to supply a five-group star. |
| $(1,2)^3,(2,1)^3$ | One singleton would have to meet three disjoint flags. |
| $(1,2)^2,(2,0),(2,1)^3$ | The zero-singleton axis cannot supply a five-group star. |

For $(1,1),(1,2),(2,1)^4$, project a direction $i$ of
type $(2,1)$. It has five marks and $U-u_i=6$. The combined
price must reach 25 because there are odd transverse flag
counts. Thus all six marks outside the transverse flags
must be eligible, and the minimum boundary charge must be
three. If the flag stars are adjacent, orient to avoid the
internal penalty. The internal direction then has no
eligible boundary group at either star even though it has
a singleton mark, contradicting eligibility of all six.
If the stars are disjoint, both must be balanced under
the two choices at each star: their total expected charge
is three and their minimum must be three. Toggle just one
of these balanced stars. In both choices the combined price
is at most 25 and one slab has price twelve. The same
five-parity argument would force all transverse flag
counts odd, contradicting their even entries.

For $(1,2)^5,(3,1)$, project the seven-mark direction with
three flags. Make the internal orientations consistent as
in [the orientation bound](Flag-Price.md#orienting-the-flags).
The combined price is at most $20+\lfloor10/2\rfloor=25$ and
at least 25 by odd transverse counts. There are exactly
five positive one-unit groups, since their minimum charge
is at most five and any deficit in these or other groups
would make the price too small. Each positive group has just
one original mark and adds a flag to both slabs. For each
transverse direction let $k_j\in\{0,1,2\}$ be the number of
these groups. There is also exactly one projected flag from
the single original flag on that axis. If $k_j=2$, the
price-twelve slab must place this additional flag in the
other slab to have an even count in $j$. But its original
opposite pair supplies one unflagged mark in the price-twelve
slab outside the two new flags. This contradicts price
equality. Therefore $k_j\le1$ for all $j$, and $\sum_j k_j=5$
gives $k_j=1$ everywhere. The price-twelve slab then has
two flags in every direction. All its marks belong to
these flags by the equality theorem, which gives price ten.
This is the final contradiction.

## Two-mark directions

The [singleton bound](Checkerboard-Slabs.md#the-bound) excludes
any direction with fewer than two marks. The
[bound for a single flag](Paired-Slabs.md#localizing-the-cost-of-a-conflicting-assignment)
excludes two opposite marks carrying a flag. For two opposite
marks without a flag, set the vertical bits to zero. Only
their common folded star contributes, at most five groups,
and each costs at most two. More sharply, with $q$ groups
having $A=B'=1$ and $t$ groups having $A=B'$, choosing between
the two constant orientations on the marked opposite pair
gives at most $5-t+\min(2q,4(t-q))\le6$ repairs, as in the
[paired-star repair](Curl-Projection.md#an-opposite-pair-in-the-vertical-list).
The two projections then have at most $25+6=31$ marks.

It remains to treat two nonopposite marks in direction zero.
After translation and permuting the other axes their reduced
distance is one of $1,2,3,4$ and their list consists of the
origin and the vertex with the first $d$ reduced bits one.
There is no vertical flag. Rebase the constants and use
the gradient freedom of the
[repair table](Curl-Projection.md#the-repair-table-in-every-dimension)
to set the vertical edge bits to zero. The remaining gradient
may be fixed on the same reduced spanning tree as in the
[finite reduction](Matching-Squares.md#finite-reduction).

All horizontal original flag counts are at most five by the
spectral bound, and each projected count is at most six by
the [group estimate](Flag-Price.md#the-price-of-removing-one-direction).
Since the vertical bits are zero, the combined price of the
two projections never exceeds the original horizontal mass
of 25. A group away from both marked centers cannot have a
single original flag, because $A=B'=0$. If it had two, the
projections would keep both, decreasing the price relative
to its four original marks by two. A group meeting only one
marked center likewise cannot have two original flags: in
that case $A=B'=0$ also follows, since the equal values cannot
both be one. Such a decrease of two would leave combined
price at most 23, which is impossible.

The [four-case generator](two_center_price.py) incorporates
these center constraints into the original cube test. For
each group it constructs the two projected bits $x+B'$ and
$y+B'$ and the exact repaired marks. A projected edge is
marked if its original mark or its projected flag is present.
Price counts each projected flag once and each projected
mark outside flags once. Each slab must have at least
sixteen marks and price at least twelve. If its price is
twelve the generator enforces both equalities of the
[five-cube theorem](Flag-Equality.md#theorem).

The [ordered RUP checker](square_rup.cpp) derives the empty
clause for all four nonopposite distances.

| Reduced distance | Checked RUP inferences |
|---:|---:|
| 1 | 334031 |
| 2 | 519334 |
| 3 | 359300 |
| 4 | 247199 |

For replay use:
~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B two_center_price.py --checker /tmp/square_rup
~~~
