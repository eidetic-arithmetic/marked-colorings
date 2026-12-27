# Parity of the price at twenty-six marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection),
**$b_6\ge27$**. Thus an odd disjoint graph of five-sets on twelve
points with $PRP^{\mathsf T}=0$ requires **at least 115 vertices**.
Indeed [the elevenfold matching bound](Witt-Period.md#the-result)
gives $N(11+16)\ge49+66$. This permits 25 additional colored
sites in the [winding test](Winding-Deletion.md#the-bound-on-the-remaining-misses).

Use the [flag price and its projection bounds](Flag-Price.md)
and the [five-cube price equality](Flag-Equality.md). The equality fact
needed here is that in a five-cube of price twelve with at most six
flags in each direction, the flag count in each direction is even.

Write $s_i,t_i,u_i=s_i-2t_i$ for the number of marks, flags and
marks outside flags in direction $i$. Set $U=\sum_i u_i$. Suppose
$m=26$, using the [26-mark bound](Flag-Price.md#twenty-six-marks-on-the-six-cube).
Every $s_i\ge2$. Indeed with at most one mark in a direction the
ordinary projection needs at most five repairs, giving fewer than
32 marks in the two projections. If $s_i=2$, its two marks cannot
be opposite: the [paired-star repair bound](Curl-Projection.md#an-opposite-pair-in-the-vertical-list)
would give at most $24+7=31$ marks.

## All projections can use the five-cube price

For any fixed direction $j$, let $R_j$ be its flag set in the folded
five-cube and let $d_i$ count the boundary edges of $R_j$ in direction
$i\ne j$. Each boundary edge requires a mark in its group of four
$i$-edges, and the groups are disjoint. Even for the price, each
such group contributes at least one unit. An opposite pair of
$i$-edges is contained in one group, so its discount cannot join
two groups. Thus
$$
  s_j+|\partial R_j|\le m,\qquad
  |\partial R_j|\le\sum_{i\ne j}(s_i-t_i).
$$
The spectral bound of [Flag-Price](Flag-Price.md#applying-the-prices-in-all-six-directions)
gives $|\partial R_j|\ge t_j(16-t_j)/4$. When $t_j=6$ the boundary
is even, so the spectral lower bound of 15 rounds up to 16. It
follows that all $t_j\le5$.

Project along $i$, choosing the vertical bits supported on one end
of each flag as in [Flag-Price](Flag-Price.md#the-price-of-removing-one-direction).
A horizontal group with an original $j$-flag contributes at most
one $j$-flag in each slab. A group with no original $j$-flag can
contribute a new one only if both reduced edges meet the vertically
marked list, so it needs two $i$-marks. Such a group is outside the
$d_i$ boundary groups. Consequently in either slab the number
of new $j$-flags is at most
$$
  \left\lfloor(s_i-d_i)/2\right\rfloor
  \le\left\lfloor(m-s_j-|\partial R_j|)/2\right\rfloor.       \tag{1}
$$

We rule out seven or more $j$-flags in a projected slab. Here the
bounds on $t_j$ and the boundary concern the original six-cube.

* If $t_j=5$, the boundary is odd and the spectral bound gives
  at least 15. Thus at most one flag can be created.
* If $t_j=4$, at least three new flags require six $i$-marks.
  Since $s_j\ge8$ the even boundary must be at most 12, so it
  is exactly 12. The four vertices induce a four-cycle in the
  triangle-free folded cube. Its labels alternate between two
  axes. If $i$ is one of these axes, the original flags occupy
  only two groups, and at most three new groups can contribute.
  Otherwise $d_i=4$, so $s_i\ge10$, and the other two axes
  outside the cycle also require four marks each. The two cycle
  axes each have at least two marks. This exceeds $m=26$.
* If $t_j=3$, four new flags require eight $i$-marks outside the
  boundary. The boundary is at least 11 by triangle-freeness
  and is odd, so it must be exactly 11. The flags induce a
  two-edge path. If $i$ is on that path, the original flags
  occupy only two groups, and the slack $m-s_j-11\le9$ allows
  at most four new ones. Otherwise $d_i=3$ and $s_i\ge11$.
  Each of the other two axes outside the path requires at
  least three marks, and the two path axes require at least two
  apiece. With $s_j\ge6$ this gives at least 27 marks.

Thus a projection with seven flags in a direction is possible
only along an axis $i$ with $s_i\ge12$. For $t_j=0,1$ this
follows from the number of new flags alone. For $t_j=2$, if
the two original flags share a group at least six new ones
are needed. If they occupy distinct groups, $d_i=2$, and
five new flags plus the two boundary marks also give $s_i\ge12$.
Every other axis has at most six marks, and some other axis
has exactly two. This latter axis has no flag. Its two projections
are light, meaning each direction has at most six flags, and
their combined price is at most $26-2=24$. Both prices are
twelve. In the two slabs the sum of the projected flag counts
in each transverse direction agrees modulo two with the original
flag count, since group by group the two new bits sum to $x+y$
in the [repair table](Curl-Projection.md#the-repair-table-in-every-dimension).
The equality fact therefore makes every $t_j$ even.

The axis $i$ with $s_i\ge12$ cannot have $t_i=4$. If its
original projection had a heavy direction with $t_j=2$, the
outside marks number at most fourteen and their price is at
least $|\partial R_i|\ge12$. The two transverse flags already
give a discount of two. Hence the boundary is exactly 12.
If instead $t_j=0$, seven new flags need $s_i\ge14$, leaving
at most twelve outside marks and again forcing boundary size
12. In both cases $R_i$ induces a four-cycle. Its three
transverse axes require four marks each and its two cycle axes
at least two each, exceeding the outside budget.

Thus $t_i\le2$. Orient its flags so that the combined price
of its two projections is at most $26-s_i+2t_i\le18$, by
the [orientation bound](Flag-Price.md#orienting-the-flags).
Any five-cube has price at least eight from its 16-mark bound.
If a direction has seven flags, its boundary in the folded
four-cube is four, since its complement is a singleton.
The price is then at least $7+4=11$, by boundary groups
as above. A light slab has price at least twelve. The combined
price of at most eighteen therefore requires a direction with
eight flags in each slab. Creating an eight-flag direction
requires $s_i\ge14$: a source with no flags needs sixteen
marks, and a source with two needs either fourteen for seven
new flags or twelve for six new flags and two more on the
boundary. Thus combined price is at most sixteen. Equality
would leave each slab supported entirely in its eight-flag
direction. The slabs retain the original marks in all five
transverse directions, a contradiction. This establishes
lightness for all the required projections.

## The surviving directional counts

The [two price inequalities](Flag-Price.md#orienting-the-flags)
give
$$
   u_i\le2,\qquad
   s_i\le2+\lfloor(U-u_i)/2\rfloor+2[R_i\text{ is a five-cycle}].
                                                        \tag{2}
$$
The indicator can be dropped. A five-cycle requires at least
ten marks in that direction, while $U-u_i\le10$ makes the
right side at most nine.

Some $u_i=2$. Otherwise $U$ is even and at most six. If $U\le4$,
all $s_i\le4$. If $U=6$, all $u_i=1$ and again all $s_i\le4$.
Either case contradicts $m=26$.

For every axis with $u_i=2$, orient its flags to obtain a combined
price of at most $26-u_i=24$. Both projected prices are twelve,
so all transverse original flag counts are even by the same
groupwise parity argument.

If just one axis $i$ has $u_i=2$, the other five have even flag
counts at least two, since they each have at least two marks.
If $t_i\ge1$, this gives $U\le4$, which is impossible by (2).
Thus $s_i=2$. If any of the other five has more than two
flags, their even counts give at least twelve flags in all and
$U\le2$, again impossible by (2). They each have two flags and
their unflagged counts sum to four. The profile is $(2,4,5,5,5,5)$.

If at least two axes have $u_i=2$, all original flag counts
are even. A direction with four flags has at least eight marks.
If $u_i=0$, then $U\le10$ and (2) gives at most seven marks.
If $u_i>0$, its number of marks is at least nine and (2) still
gives at most seven. Thus every count is zero or two. An axis
with zero flags has $s_i=u_i=2$. If there are $a$ of these,
$U=2+4a$. The case $a=0$ gives all $s_i\le3$. If $a=1$,
a second axis with $u_i=2$ would have six marks, whereas (2)
gives at most four. Since $U\le12$ this leaves $a=2$.
The profiles are $(2,2,4,6,6,6)$ and $(2,2,5,5,6,6)$.
In every profile the axes of size two have no flags and all
other axes have exactly two.

## The projection at a two-mark axis

Choose an axis $v$ with two marks. Its flags vanish, so the
vertical bits can be set to zero. In the folded reduced cube
write $S$ for the two distinct marked centers. The combined
price of the projections is exactly 24, the original horizontal
mark count. No group can increase the price here. In fact a
group requiring two new flags has $A=B'=1$, and this requires
two original marks since the vertical bits vanish. Consequently:

* A group with one original flag must need exactly one repair,
  since its projected flag can contribute no price saving.
* A group with two original flags has four marks and must have
  $A=B'=1$, since keeping both projected flags would decrease
  the price.

At least eight repairs are needed by the two 16-mark bounds.
All charged groups are incident to $S$. In a boundary group
at a center the only possible charge is one, with an original
flag, one mark in each slab, or an extra mark in the slab
without the new flag.

Consider a star at one reduced center in either slab. If every
incident group has at least one original mark in that slab and
every flagged group there has exactly one original mark, the
[projected switch](Curl-Tight.md#switching-after-projection)
keeps or lowers the price. Indeed each flagged group contributes
$1-w_t$ to the price relative to the original marks, with $w_t$
original marks in that slab. The switch flips the parity of
the flag counts in all five directions, since it changes one
group per direction. It remains light, since before the switch
each direction has at most $t_j+1\le3$ flags. Thus price twelve
and the equality fact rule out this switch.

### Disjoint stars

If the stars of the two centers are disjoint, no group can
have $A=B'=1$. Every original flag therefore charges one unit
and there are either eight or ten charges. Ten charges give
a full star with a switch of the forbidden type. With eight
charges there are four active directions, each having one
flagged group at each center. The common omitted axis $k$
has $t_k=0$ and hence $s_k=2$. The two projected flags of
each active direction belong to the same slab by parity.
The total repaired marks is 32, so each slab has 16 marks
and four flags, on two of the active directions.

The $k$-group at either center has no marks in either slab:
any mark there would permit the forbidden switch. Fix a slab
and translate its two flagged groups at each center by $k$.
Each gives a boundary demand for an exterior $k$-group unless
the translated flag is present. A translated flag at the
other center can occur only when the center displacement is
the sum of that flag's axis and $k$. There is at most one such
flag axis: two unordered pairs of axes cannot differ by all
five reduced axes. If this cancellation occurs, the two
demands in the other flag axis use distinct $k$-groups since
the centers are not adjacent. If there is no cancellation,
there are four demands and a $k$-group serves at most one
demand from each center. Thus each slab contains at least
two original $k$-marks, contrary to $s_k=2$.

### Adjacent centers

Let $k$ be the direction of the shared group. It is the only
$k$-group that can have any original flag or any new flag.
If it has two original flags they annihilate on projection,
by the group equality rule. If it has none, a new flag
there would give odd projected flag counts, which is forbidden.
Thus the shared group requires no repair. All eight boundary
groups must charge one. If the shared group contained any mark,
switching at one of its centers in that slab would again
keep or lower the price while changing its flag parity.
It follows that $t_k=0$ and $s_k=2$.

Project now in direction $k$. Disjoint stars have already
been excluded, and their shared group must be in direction
$v$: this is the only other direction with no flags.
Viewed in the folded six-cube, the original $v$-marks occupy
opposite sides of a $(v,k)$-square, and the $k$-marks occupy
opposite sides of another such square. These squares are
disjoint, since the shared group in the $v$-projection
contains no $k$-mark.

For each of the four remaining axes $j$, its two original
flags are in different groups in either projection. Each of
these groups requires one repair and hence is incident to a
marked edge in the projection direction. Thus a flagged
$j$-edge of the folded six-cube joins the two squares. Quotient
by the translations in directions $v,k$. The squares become
distinct vertices in the folded four-cube. Two vertices
there can be joined by at most one of its four direction
labels, contrary to the four joining axes above.
