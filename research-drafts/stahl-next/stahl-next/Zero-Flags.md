# Thirty-one marks when there are no flags

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube, if all opposite flags vanish, there are
**at least 31 marks**. The proof uses the five-cube price and
width bounds and a four-case replay on an 18-mark slab.

Take a minimum-size solution with no flags and suppose $m\le30$.
Project off a direction $v$ using zero vertical bits. Write $s_v$
for its marked edge count. Both slabs are
[light](Light-Slabs.md#result), and their combined price is at
most $m-s_v$. Thus each $s_v\le m-24$. This is already impossible
for $m\le28$.

In a horizontal group there are no original flags, so the two
projected flags are equal and appear together in the slabs.
A group with new flags has $A=B'=1$ and at least two original
horizontal marks. If it has $w$ marks, its combined price is
two instead of $w$. In a fixed direction $j$ the groups are
disjoint on the vertical edges as well, and each new flag group
uses at least two vertical marks. Thus there are at most
$\lfloor s_v/2\rfloor$ new flags on axis $j$ in each slab.

## The directional counts

If $m=29$, the counts must be $(4,5,5,5,5,5)$. Project a five-mark
axis. Both prices are twelve since their combined price is at
most 24. Every projected flagged axis has an even positive count,
at most two. Its two groups each have exactly two original marks
since the price cannot decrease below 24. Moreover every original
mark in that axis is in these groups, since both slabs have flags
and [price equality](Flag-Equality.md#theorem) forbids extra
marks on flagged axes. Thus only the original four-mark axis
can be flagged. The resulting price and flag count give at most
14 marks in each slab, a contradiction.

If $m=30$ and an axis has six marks, make it vertical. Again
both prices are twelve. Any flagged direction has two projected
flags and four original marks by the same argument. There must
be at least two flagged directions to reach 16 marks in either
slab. If there are exactly two, both slabs have 16 marks.
Each of the three remaining horizontal axes has at most six
original marks, so by the [width bound](Flag-Equality.md#four-marks-on-each-live-axis)
its marks must all lie in one slab. Each slab needs eight
unflagged marks and one receives at most one of these axes,
which is impossible. Thus there are at least three four-mark
directions. The only total of thirty with at least one six and
at least three fours, and no count above six, is $(6,6,6,4,4,4)$.

It remains here to exclude the profile with all counts five.
A marked edge whose opposite is absent must uniquely serve some
nonzero square in its own direction, by minimality. The opposite
square also has nonzero curl because all flags vanish. Its
parallel mate opposite the original square's unmarked parallel
edge must be marked. This is another mark with its opposite
absent, and its reduced vertex differs from the first by
the complement of one axis. In particular no direction has
exactly one mark of this kind. Every five-mark direction
therefore has at most one pair of opposite marks.

Project any such five-mark axis. Its price-twelve slab needs
at least two flagged directions, each of count two by evenness
and the upper bound $\lfloor5/2\rfloor$. We show there are
at most two. If there is no opposite vertical pair, each new
flag group in direction $j$ needs two marked reduced vertices
at displacement $\mathbf 1+e_j$. A flagged direction needs
two disjoint such pairs among the five vertices. The pairs of
two distinct flagged directions form an alternating four-cycle:
the only alternative for four distinct edges from two matchings
on five vertices is a path of length four, and four alternating
steps in these two labels return to the start. A third label
$\mathbf 1+e_k$ cannot connect two vertices of the four-cycle,
so it could use only one pair involving the fifth vertex.
If instead an original opposite vertical pair is present, it
can serve one group per direction. Each flagged direction
then requires a pair at distance four among the three remaining
marks. Three vertices cannot be pairwise at distance four in
a five-cube, so again there are at most two such directions.

Thus the price-twelve slab has 16 marks, of which eight belong
to its two flagged axes. The other three axes each have five
original marks. Exactly two of them are live in this slab,
with four marks each by width. Their counts in the other slab
are $1,1,5$. Both slabs cannot have price twelve: that would
require sixteen original marks outside the two flagged axes,
where there are only fifteen. Their combined price is at most
25, so it is 25 and the second slab has price thirteen. But
each original two-flag set in the second slab's folded four-cube
requires two marks in a transverse direction unless the two
flags are adjacent in that direction. The two axes with one
mark would each have to join the same two flagged vertices.
The folded four-cube has just one direction between any two
vertices, a contradiction.

## The 18-mark slab

In a five-cube with 18 marks, three axes having two flags and
four marks each, and two flag-free axes, **the two flags of each
flagged axis are nonadjacent** in its folded four-cube.

If a pair is adjacent, place its axis at zero and put the
other flagged axes at one and two. Sort the last two,
unflagged axes by marked size. The pair can be translated to
$0$ and its neighboring vertex in the folded four-cube.
The displacement is $1$ for either other flagged axis, $4$
for the first unflagged axis, or $7$ for the second unflagged
axis, using the representative opposite to $8$. The smaller
unflagged size is $0,1,2,3$. For each size check all three
displacements in the [generator](zero_flag_slices.py), using
the [ordinary finite reduction](Matching-Squares.md#finite-reduction)
without extra marked witnesses.

| Smaller unflagged size | Displacement 1 | Displacement 4 | Displacement 7 |
|---:|---:|---:|---:|
| 0 | 1115 | 1603 | 1112 |
| 1 | 1176 | 1479 | 1200 |
| 2 | 1376 | 1384 | 1438 |
| 3 | 1759 | 1795 | 1463 |

The table records independently checked RUP inferences with
CaDiCaL 2.1.2.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B zero_flag_slices.py --checker /tmp/square_rup
~~~

### Two further consequences of the same replay

The unflagged sizes in that 18-mark case must both be three.
For smaller size $0,1,2$ the two remaining displacements up to
interchanging the two other flagged axes and taking complements
are $3$ and $5$. The respective inference counts are
$(1111,1114)$, $(1203,1175)$ and $(1445,1372)$.

There is also no 20-mark solution with four marks per direction,
four directions each carrying two flags and none in the fifth.
With the flag-free axis last, take the first pair of flags in
direction zero. Its displacement may be along another flagged
axis, along the unflagged axis or at distance two. Up to the
permutations of the three other flagged directions these are
$1,7,3$, giving 1712, 1382 and 1235 checked inferences.

## The three large axes

Consider the surviving profile $(6,6,6,4,4,4)$.
Call the size-six directions large and the size-four directions
small. In the projection of any large axis $v$, the proof above
shows that all three small axes have two flags in both slabs,
both prices are twelve, and both slabs have exactly 18 marks.
In each small direction $j$ its original marks form two new
flag groups, with exactly two original marks each.

We claim that every small direction has two physical opposite
pairs. If it had one such pair and two singleton marks, the
physical pair lies within one group in every large projection.
The two remaining singletons would have to collapse to the
same group under each large projection. Their distinct folded
$j$-edges cannot differ by translation in two different axes.
If it had four singleton marks, its four folded $j$-edges
would be invariant under translation in all three large axes
because they pair off for every projection. These three
translations are independent in the folded five-cube indexing
$j$-edges, so their orbits have size eight. This proves the claim.

For each small $j$, the two folded $j$-edges determine the
two flags in every large projection. By the 18-mark result
their projected positions have distance two in the folded
four-cube. The difference of the original folded positions
can be represented on five coordinates. On omitting any
large coordinate its weight must become two, since weight
two is its own complement on four coordinates. Thus its
support is either all three large axes, or the two other
small axes. These represent the same folded displacement.

In the folded six-cube, quotient the vertices by translations
in the three small directions. The fibers are three-cubes
on those directions, and the quotient is the folded three-cube
with its three different large labels. The two marked edges
in each small direction $j$ lie in one such fiber $C_j$.
For a fixed large $v$, both new groups of small $j$ require
a total of at least four original $v$-marks in the pair of
fibers $\{C_j,C_j+v\}$. Two different pairs of fibers would
therefore need eight original $v$-marks, exceeding six.
Thus any two distinct demanded fibers would have to be joined
by every large direction, impossible in the folded three-cube.
All marked small edges lie in a single fiber $C$.

## Removing the curl

Let $b$ be the antipodally invariant edge bit which is one
on the marked small edges and zero elsewhere. On any mixed
square connecting a small and a large axis, its ordinary
curl is precisely the original curl. Each folded marked
small edge supplies a new group in the large projection,
so the original mixed curl is one on that square. A mixed
square with no marked small edge has zero original curl.
The square cannot contain two marked small edges, since
translation in a large axis leaves the fiber $C$.
Large-large curls are zero in the original and in $b$,
since no projected large direction gains a flag.

Finally, the small-small curls of both lists vanish outside
$C$. Their difference is a square cocycle whose mixed
curl is zero. The three-face identity along any large axis
makes the difference on a small-small square equal to the
difference on its translate outside $C$, hence zero. Thus
subtracting $b$ removes all curl and preserves the original
flags, because $b$ is invariant. Integrating the remaining
edge list as $DF$, the zero flags say
$D_i(F+BF)=\delta_i$ on every axis. But $F+BF$ is invariant
under total opposition, contrary to the odd sum of the
$\delta_i$. This rules out $m=30$.
