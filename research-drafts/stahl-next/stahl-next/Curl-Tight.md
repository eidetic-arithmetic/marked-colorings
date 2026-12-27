# The last repair unit at twenty-three marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection),
**$b_6\ge24$**. Thus an odd graph of disjoint pairs of five-sets
on twelve points with $PRP^{\mathsf T}=0$ uses at least
**100 distinct vertices**. Indeed averaging the matching count
gives at least $24\cdot33/8=99$. At equality the count would be
constant at 24, contradicting [divisibility by sixteen](Matching-Periods.md#recovering-the-middle-layer-by-disjoint-switches).
The argument uses the
[dimension-five bound of 16](Matching-Squares.md#sharp-through-dimension-five),
and the [repair table](Curl-Projection.md#the-repair-table-in-every-dimension).

Suppose $m\le23$. By the [23-mark bound](Curl-Projection.md#the-unconditional-graph-bound)
we can assume $m=23$. Choose a direction $v$ with at most three
marks. Use $S,m_H,L$ as in the repair table. A group means the
four horizontal lifts of a reduced edge and its opposite. In
the folded reduced cube we identify this group with the edge
between the corresponding pairs of vertices. A group with
$A\ne B'$ will be called different, and one with $A=B'$ equal.
The total repair cost must be at least $32-m_H$.

## Switching after projection

In either projected slab one may toggle the pair bits on the
star of any folded vertex without changing any reduced square
bit. More generally, let $P$ be a bit on the folded cube,
viewed as an antipodally invariant bit on reduced vertices.
Choose a reduced vertex potential $q$ with $q+\bar q=P$
and add its gradient to the projected edge bits. This toggles
the pair bits by $DP$ and preserves the ordinary curl. Taking
$P$ to be the indicator of one folded vertex gives the star
switch. If a group contains $w_t$ original marks in slab $t$,
its exact charge there is $2-w_t$ when the projected pair bit
is one, and zero when that bit is zero.

## The sparse direction without an opposite pair

Take $b=0$, as $r_v=0$. Only reduced groups incident to $S$ can
cost anything. With at most one member of $S$ there are at most
five groups, each costing at most one. With two members of $S$
and no adjacent images in the folded cube there is no equal group
with $A=B'=1$, so $L\le m_H/2$. If the images are adjacent there
is one internal group, costing at most two, and just eight
boundary groups, costing at most one apiece. Thus when $|S|=2$
we always get $m_H+L<32$.

With three members of $S$ the only possible equality
$m_H+L=32$ occurs with two equal groups having $A=B'=1$.
Indeed $m_H=20$ and the [first projection bound](Curl-Projection.md#no-opposite-vertices-in-the-vertical-list)
gives $L\le m_H/2+q$ for $q\le2$ such groups. The two groups
are the two internal edges of a path on the images of $S$ in
the folded five-cube. Equality requires two marks in every
charging group and no other horizontal marks. There are eight
different groups on boundary edges of $S$. In each of them
repair gives a flag in one projection and a single mark in the
other. Each internal group supplies a flag in both projections.
Thus the projections have the same folded marked support $E^*$,
consisting of the two internal and eight chosen boundary edges,
and each of these ten edges carries a flag in at least one
projection.

Any center with one chosen boundary edge has all its boundary
edges chosen. In fact suppose $sj$ denotes a chosen edge at
center $s$ in direction $j$, and the edge at $s$ in direction
$k$ is absent. Write $z=s^j$ for the exterior endpoint. Neither
$s^k$ nor $z^k$ is a center. The first assertion follows since
the missing edge is not internal. For the second, if $s$ is
the middle center, the other centers are at distance one and
cannot be reached by two distinct steps. If $s$ is an end
center, the only center at distance two is the other end, with
unique unordered pair of directions along the center path. One
of those directions is internal at $s$, so it is neither $j$
nor $k$. Here uniqueness uses the fact that two distinct pairs
of directions cannot differ by all five axes after folding.

In a projection where $sj$ is flagged, the translated
$j$-edge at $s^k$ is unmarked, so the $j$-flag has a boundary
in direction $k$. Neither $k$-edge on the folded square is
marked. This contradicts the [opposite-pair boundary test](Matching-Squares.md#the-boundary-of-the-opposite-pairs).
The middle center has three boundary edges and the end centers
have four each. Hence the eight chosen edges are all the
boundary edges at the ends and none at the middle.

At an end center the four boundary groups contribute one
repair each and its internal group contributes two. All five
groups have two original marks. Switch at this end center
in both projections. In each incident group this replaces
its charge $c$ by $(4-w)-c=2-c$. The star's total charge
falls from six to four, contradicting $m_H+L\ge32$.

## The sparse direction with an opposite pair

Write the opposite pair as $p,\bar p$ and, if present, the third
mark as $u$. The five paired groups cost at most seven for a
suitable choice of $b$, as in the repair table. With just the
pair this gives $m_H+L\le21+7<32$.

If $u$ is present, each group outside the paired star that
charges anything meets $u$ in one reduced edge and has
$A\ne B'$. Such a group charges at most one. If at most four
of these groups charge, then $m_H+L\le20+7+4<32$.

Otherwise five such groups charge, all at the folded vertex
$[u]$. Its whole star is disjoint in edges from the paired
star. Each group has an original opposite-pair flag and
hence contains an original mark in each slab. Each also has
a projected pair bit equal to one in just one slab, requiring
one repair there. At least three of the five repairs occur
in a single slab. Switch at $[u]$ in that slab. The switch
removes at least three units and adds at most two, with no
change in any paired group. This gives $m_H+L<32$ as well.
