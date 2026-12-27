# An extra unit at one full star

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube, suppose a vertex has all incident edges
marked and the antipodal vertex has at least one incident
mark. Write $m$ for marks and $F$ for flags. Then
$$
                    m+F\ge34,\qquad m+\tfrac45 F\ge33.
$$
This covers one star in the [fourth weighted test](Separated-Stars.md#sufficient-cube-tests).

With zero flags the [star bound](Star-Zero-Flags.md#result)
gives $m\ge34$. With positive flags, the
[transverse price theorem](Transverse-Prices.md#result)
gives $m+F\ge33$. To prove the first bound it therefore
suffices to exclude $m+F=33$ at $28\le m\le32$, using
[the 28 minimum](Curl-Pressure.md#result). For the second
bound only $(m,F)=(28,6)$ then remains.

## Simplifying the possible solutions

Check those five cases first, then $(28,6)$. At every stage
**all unflagged marks are essential**. Deleting one would
contradict the transverse price theorem in the first five
cases, since $m-1+4F/5=32-F/5$. In the last case deletion
would leave just 27 marks. Thus each unflagged mark is
the only mark of its direction in some square with nonzero
ordinary square sum.

Also **no flag can be removed** by flipping the bit of
either of its edges. This would preserve all marks and
leave a smaller flag count, already excluded for this
star by the same results or an earlier case. Consequently
each physical edge belonging to a flag lies on a square
with neither transverse edge marked. Indeed in the
[ordinary curl formulation](Matching-Squares.md#curl-and-removing-a-flag)
this is the only possible failure after flipping its bit.
In particular the star edges are unflagged.

Write $s_i,t_i,u_i=s_i-2t_i$ for marks, flags and marks
outside flags in direction $i$. For $m\le31$ use the
[four-flag cap](Local-Curl.md#result). At $m=32$ there
is only one flag. Thus the internal orientations in every
[price projection](Flag-Price.md#orienting-the-flags) can
be aligned. Every aligned choice gives light slabs. In fact
$k$ projected flags in axis $j$ after dropping axis $i$
imply
$$
                 s_i\ge2k-t_j,\qquad s_j\ge2k-t_i .
$$
The first is the [vertical mark count](Light-Slabs.md#counting-the-original-marks-of-a-heavy-direction).
For the second, at least $k-t_j$ groups are new. Each
requires two original horizontal marks except possibly at
the boundary of the vertical flag set, where one suffices.
There are at most $t_i$ such exceptions on this axis.
Together with $2t_j$ original flag marks this gives the
second inequality. Since the other four axes each have
at least [two marks](Checkerboard-Slabs.md#the-bound),
$k\ge7$ would give $m+F\ge36$.

Let $\epsilon_i$ be one if some other axis has an odd
flag count and zero otherwise. Then
$$
       \max(2,2t_i+1)\le s_i,\qquad u_i\le m-26+\epsilon_i .
$$
The first inequality uses the unflagged star marks. For
the second project along $i$, minimizing boundary charges.
The combined price is at most $m-u_i$. One slab contains
the star and pays at least thirteen, the other pays at
least twelve. If the latter has price twelve then all
its flag counts are even. With $\epsilon_i=0$ the
[parity identity](Flag-Equality.md#transferring-parity-back-to-six-dimensions)
then forces even counts in the star slab too, so the star
slab pays at least [fourteen](Full-Star-Slabs.md#result).

## Axes at the upper bound

If $u_i=m-25$, every optimal orientation puts price
twelve in the slab away from the star and thirteen in
the star slab.

* With $t_i=0$ set vertical bits to zero. The projected
  flags on the slab away from the star have even counts.
  No group decreases the price, since none can increase
  it from its original count of marks. In particular if
  the group has no original horizontal flags and one
  of its squares has nonzero sum, both do and the
  group gives a flag in each slab. Thus each of these
  squares has exactly one horizontal mark.
* With $t_i=1$ all five groups at the folded flag vertex
  must each have just one original horizontal mark.
  Indeed the minimum boundary charge has to reach two.
  Each eligible group has just one mark and can charge
  one of the two orientations. With at most four eligible
  groups both orientations would have to cost two.
  But changing the orientation reverses the projected
  flag parity on every axis in the slab away from the
  star, which has to pay twelve for either choice.
  This is impossible by [price equality](Flag-Equality.md#theorem).

## Finite check

Translate the specified vertex to the origin. Sort the $t_i$
in decreasing order. Enumerate the six counts between zero
and four summing to $F$, keeping just those with
$\sum_i(m-26+\epsilon_i)\ge m-2F$. On the first axis choose
any folded flag. Its representative of smaller weight in the
other five coordinates has weight one or two, since it cannot
be incident to the origin. By permuting those coordinates
within equal flag counts, put its ones first in each block.
Within each remaining block of ties, sort the numbers of marks
in decreasing order.

Use [the generator](star_flags.py). The flags are exact by
axis, with the stated total mark upper bound and directional
constraints. The normalization uses a disjunction over the
possible chosen flags. For each axis the count reaching
$m-25+2t_i$ marks triggers the applicable projection tests
above. In a projection with $t_i=0$ the reduced flag bit at
edge $e$ on the side away from the origin is its original
pair bit plus the ordinary square sum on the opposite
vertical square by the [repair table](Curl-Projection.md#the-repair-table-in-every-dimension).

The generator includes essentiality and flag nonremovability,
the [local curl equations](Local-Curl.md#local-equations)
and the ordered row tests, using the natural order for
exact parity. Opposite square variables are identified when
both directions have no flags. With CaDiCaL 2.1.2 the
[ordered RUP checker](square_rup.cpp) derived the empty
clause in all 19 cases, with 2,605,461 checked inferences.

| Marks | Flag totals | Profiles | Checked inferences |
|---:|---:|---:|---:|
| 28 | 5, 6 | 10 | 428504 |
| 29 | 4 | 3 | 338490 |
| 30 | 3 | 3 | 607066 |
| 31 | 2 | 2 | 625020 |
| 32 | 1 | 1 | 606381 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B star_flags.py --checker /tmp/square_rup
~~~
