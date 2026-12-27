# Thirty-two marks when there are no flags

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [six-cube matching tests](Matching-Squares.md#an-exact-projection),
if all opposite flags vanish, there are **at least 32 marks**.
It remains to exclude 31 by the [zero-flag bound](Zero-Flags.md#result).

Take a minimum-size zero-flag solution. All projections in
this note use zero vertical bits. They are light because
seven new flags in one direction would require fourteen
original marks on that horizontal axis and fourteen on the
projecting axis. The other four original axes have at
least two marks each. Both slabs pay at least twelve, and
their combined price is at most $31-s_v$ for projecting
axis $v$. Hence every size is at most seven.

For a projection along an axis of size six, at least one
slab has price twelve. The projected flag sets agree
between slabs, and each flagged direction has two flags:
its parity is even and the number is at most three.
There are two or three flagged directions, since a
price-twelve slab needs at least 16 marks, four flagged
directions would be the excluded
[20-mark equality case](Zero-Flags.md#two-further-consequences-of-the-same-replay),
and five would give price ten by equality.

If there are two flagged directions, the price-twelve slab
has 16 marks. Its unflagged sizes are $4,4,0$ by
[width](Flag-Equality.md#four-marks-on-each-live-axis).
Both live unflagged axes have original size at least six.
A size at most five would leave at most one mark in the
other slab. A shared size-two flag set would have to be
adjacent in this direction and in the distinct direction
absent from the 16-mark slab, by the boundary condition.
If there are three flagged directions, every original
axis of size at most four is flagged. Indeed the
price-twelve slab is an
[18-mark equality case](Zero-Flags.md#the-18-mark-slab)
with unflagged counts three and three and nonadjacent
flag pairs. An unflagged original axis of size at most
four would leave at most one mark in the other slab.

## No seven-mark axis

If an axis has seven marks, both its projected slabs pay
exactly twelve. Each flagged direction has two flags and
four original marks, as in the six-mark projection at
$m=30$. Exactly two flagged directions would make both
slabs 16-mark slabs. Each of the three unflagged axes
has at most seven original marks and would therefore
lie wholly in one slab by width. They cannot partition
into two groups each supplying eight marks. Thus there
are three size-four axes and the profile is
$(7,7,5,4,4,4)$ or $(7,6,6,4,4,4)$. Call the size-four
directions small and the others large.

Each seven-mark projection flags all three small axes.
For $(7,6,6,4,4,4)$, each six-mark projection flags only
small axes by the two possibilities above. Hence neither
profile has a large-large curl. Each small direction
interacts with at least two large directions. If it
interacted with just one, its mixed curl with that
direction would be invariant under the two other large
translations by the three-face identity. A nonzero
square would then have a four-square folded orbit,
requiring eight physical marks in the small direction.

Each small axis consists of two physical opposite pairs.
Every interacting projection uses its four marks in two
groups with two original marks each. One opposite pair
and two singleton marks would force the singletons to
collapse together in two different large directions.
Four singleton marks would form a square of folded
positions invariant in the two active directions.
Projecting off a seven-mark axis would make the two
flags adjacent in the other, contrary to the 18-mark
equality condition.

Subtract the invariant edge bit on the marked small
edges. Its ordinary curl agrees on every interacting
large-small pair: the two original opposite pairs each
belong to one new group of that projection. For an
inactive large-small pair the difference is invariant
under both other large translations, since the other
mixed curls and all large-large curls have been removed.
A nonzero bit would need a four-square folded orbit,
each square containing one of the two marked small
edges, which cannot occur.

All remaining small-small curls are invariant under the
three large translations. A nonzero bit would need an
eight-square folded orbit, each square containing one
of the four marked folded edges of its two directions.
Thus all curl vanishes after subtracting an invariant
bit. This preserves the zero flags and contradicts odd
parity, as in the [30-mark proof](Zero-Flags.md#removing-the-curl).

## At most two six-mark axes

A zero-flag direction with at most one curl neighbor projects
with at most $\lfloor s_v/2\rfloor$ new groups, each requiring
at most two repairs. Its two slabs would use at most $m$ marks.
Thus every original direction has at least two curl neighbors.

In $(6,6,6,6,5,2)$ and $(6,6,6,6,4,3)$, the smallest direction
cannot be flagged in any six-mark projection. It has at most
one remaining curl neighbor, so both profiles are impossible.

In $(6,6,6,5,5,3)$, each six-mark axis flags the two five-mark
directions. Its price-twelve slab is a 16-mark slab with
unflagged sizes $4,4,0$, from the transverse sizes $(6,6,3)$.
If the other slab paid twelve, it would have size 16 and
unflagged sizes $2,2,3$, violating width. Hence its price
is thirteen and every new group has two original marks.
In either flagged five-mark direction, the fifth mark
lies outside the two new groups.

Such a five-mark axis has at most one physical opposite
pair. Otherwise its remaining singleton could not uniquely
serve an ordinary curl square and its opposite, as in the
[minimum-mark argument](Zero-Flags.md#the-directional-counts).
If it has one opposite pair, that pair must occupy one new
group in every six-axis projection, because the price-twelve
slab has no extras in that direction. The second group in
each projection must use two of the three singleton
positions. Three folded vertices cannot have an edge in
each of three different directions.

If all five marks are singleton, the two collapsed pairs
in each projection give a matching of size two on five
folded vertices. Two such matchings in different directions
form an alternating four-cycle, since an alternating
four-step path closes. A third large direction cannot
join vertices of that cycle and cannot supply both pairs
using just the fifth vertex. Here three distinct large
translations are independent in the folded five-cube
indexing the five-mark axis. This excludes the profile.

## The profile with two four-mark axes

In $(6,6,6,5,4,4)$ call the size-six directions large.
The curl graph among them is a matching. A projection
with two flagged directions has both other large axes
unflagged, and a projection with three flagged directions
must include both four-mark axes.

Each four-mark axis interacts with at least two large
directions. If it interacts with just one, that large
direction is isolated among the large ones. Otherwise its
large neighbor also has a projection flagging both four-mark
axes. Invariance in the other two large directions would
then require eight original marks as before. If a four-mark
axis has no large neighbors, each large projection flags
exactly the five-mark direction and the other four-mark
axis. Its other slab has unflagged sizes $2,2,4$ and so
cannot pay twelve. The five-mark axis would again have
two groups of size two and a fifth mark outside them in
all three large projections. The preceding collapse
argument excludes this.

The four-mark axes are physically paired. One opposite
pair and two singletons would force the singletons to
collapse in two directions. Four singletons would form
a square under the active large translations. In either
projection the two flags would therefore be adjacent in
the other active large direction. This is forbidden in
a size-18 price-twelve slab. In a size-16 price-twelve
slab the two flags instead must be adjacent in its absent
nonlarge direction.

Subtract the invariant bit on the marked edges of the
four-mark axes. Their curls with all active large neighbors
are removed. An inactive large neighbor is isolated among
the large directions, because any large axis with a large
neighbor flags both four-mark axes. The remaining mixed
curl is therefore invariant in the other two large
directions and cannot occur on only two marked folded
edges.

If the large graph has an edge, both its endpoints flag
each other and the two four-mark axes, so neither
interacts with the five-mark axis. That axis cannot have
just the third large neighbor, since invariance in the
first two large directions would require eight marks.
All cross curls are now removed. Every remaining
nonlarge curl is invariant under the three large
translations. A nonzero square in such an orbit needs a
marked edge of at least one of its four-mark directions,
which is impossible throughout an eight-square orbit.
The remaining curl is supported on the single large
pair, contrary to the
[ordinary-curl star bound](Curl-Cut.md#an-ordinary-curl-star).

Now suppose the large graph has no edge. The five-mark
axis cannot interact with one large direction by the
eight-mark argument. It cannot interact with all three.
If all its marks are singleton, its three projections
again supply three different matchings of size two on
five vertices. If it has an opposite pair, the pair
must be in one new group of each projection, and the
other group uses a pair of singleton vertices. These
three vertices cannot be pairwise adjacent in three
different directions.

If the five-mark axis has exactly two large neighbors,
write them $a,b$ and let $c$ be the other large axis.
Its two active folded groups in direction $a$ are
translated into each other along $c$ by the three-face
identity, and similarly for $b$. The two associated
squares of folded five-axis edge positions, in
directions $(a,c)$ and $(b,c)$, each need four physical
marks. They therefore intersect in a $c$-edge with
at least three physical marks. One end is an opposite
pair and the other a singleton since the axis has at
most one physical pair. The $a$- and $b$-neighbors of
the singleton supply the remaining marks in their
respective groups. The invariant bit on the two folded
positions of the intersection has precisely the required
$a$- and $b$-differences and zero $c$-difference.
Subtract this bit as well.

If the five-mark axis has no large neighbor, there is no
extra bit to subtract. All remaining curls are on
nonlarge pairs and invariant under the three large
directions. In any nonlarge direction pair there are
at most seven marked folded edges, since the sizes are
five and four and the four-mark axes are physically
paired. An orbit of eight nonzero folded squares would
need a marked edge on each square. The remaining curl
is zero, contradicting odd parity.

## The final 19-mark slab

The remaining profiles are $(6,6,5,5,5,4)$ and
$(6,5,5,5,5,5)$. Project a six-mark axis. It cannot have two
flagged directions, since the live unflagged directions
in its 16-mark slab would need to be two other six-mark
axes. Thus the price-twelve slab has 18 marks, with three
nonadjacent size-two flag sets and unflagged sizes three
and three. The first profile's size-four axis must be
flagged.

The three flagged directions have total original size at
least fourteen. If both slabs paid twelve, all those marks
would have to lie in the six new groups, whose combined
price is twelve. This would reduce the total horizontal
price by at least two, below 24. Thus the other slab pays
thirteen and has 19 marks. The combined price 25 means
every new group has exactly two original marks. All
additional original marks in the flagged directions lie
in the 19-mark slab, since the other slab has no extra
marks on flagged axes. Consequently the 19-mark slab has
one of the three profiles
$$
                 (5,5,5,2,2),\qquad
                 (6,5,4,2,2),\qquad
                 (5,5,4,3,2),
$$
with shared, nonadjacent size-two flag sets on its first
three axes.

The [last generator](zero_flag_tight.py) fixes one flagged
axis and translates a flag there to the origin. A
nonadjacent pair in its folded four-cube has a displacement
of weight two, modulo the weight-four complement. The
representatives $3,5,6$ give all three complementary
partitions. The generator also excludes adjacency on the
other flagged axes. CaDiCaL 2.1.2 and the independent
checker give the following empty-clause derivations.

| Mark sizes | Displacement 3 | Displacement 5 | Displacement 6 |
|---|---:|---:|---:|
| $(5,5,5,2,2)$ | 1594 | 1231 | 1448 |
| $(6,5,4,2,2)$ | 1733 | 1364 | 1484 |
| $(5,5,4,3,2)$ | 1662 | 1572 | 1203 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B zero_flag_tight.py --checker /tmp/square_rup
~~~
