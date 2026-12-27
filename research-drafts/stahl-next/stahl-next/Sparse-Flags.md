# Opposite flags at low total cost

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two cube bounds

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube let $m$ count marks and $F$ count flagged opposite
pairs. Then
$$
                 m+F\ge32,\qquad m+\tfrac23 F\ge31 .           \tag{1}
$$
We exclude $m=28$ with $F=3,4$, $m=29$ with $F=2$ and $m=30$
with $F=1$. Together with [the first price](Few-Flags.md#the-cube-inequality)
and [32 at zero flags](Zero-Flags-Tight.md#result) these imply (1).
The single-flag case is covered by the independent
[single-flag theorem](Single-Flag-Tight.md#result).

In a [partial three-coloring with private active misses](Exclusive-Flags.md#averaging)
write $M$ for the misses, $G$ for the active misses, $s$ for
the number of tricolored six-sets. Then **$s\le5$ suffices for
90 misses**, including blank six-sets and arbitrary disjoint
partners. Indeed in the absence of an odd private component,
the first row of the linked table with $m+F\ge32$ gives
$$
             9126|M|+3822s-2826|G|\ge300\cdot2772 .
$$
The row is bounded by $2826+637r$ and $\sum r=6s$.
Here $9126\cdot89+3822\cdot5=831324<831600$.

## The projections used below

Write $s_i,t_i,u_i=s_i-2t_i$ for the marks, flags and marks
outside flags on axis $i$. As in [Few-Flags](Few-Flags.md#the-cube-inequality),
$u_i\le m-24$, with a saving of one if any other flag count
is odd. Use the [light projections](Light-Slabs.md#result)
with internal orientations aligned and root orientations
minimizing boundary charges.

Call a projection along $v$ tight here if its two prices add to
$m-s_v+2t_v$. Recall the [repair table](Curl-Projection.md#the-repair-table-in-every-dimension)
and [orientation rule](Flag-Price.md#orienting-the-flags).
Each group of four original horizontal lifts has two pair bits
$x,y$. Its projected bits have sum $x+y$ modulo two. In a tight
projection no group decreases in price from the count of original
marks in that group. Indeed all positive increases together
are at most $2t_v$.

For an originally flag-free transverse axis $h$, projected
flags occur in both slabs at the same positions. Each such
group needs two original $h$-marks except at a boundary of the
vertical flags, where at least one is needed. There are at most
$t_v$ such boundary groups in axis $h$. These facts follow from
[the vertical differences](Light-Slabs.md#counting-the-original-marks-of-a-heavy-direction).
If $t_v=0$ and the projection is tight, each new group
has **exactly** two original marks since its combined price
is two.

We use the following consequences when a slab has price twelve.
By [price equality](Flag-Equality.md#theorem) each flagged axis
has an even number of flags and no extra marks. If every
flagged axis has two flags, then there are either two or
three such axes. Indeed each pays two, at least two are needed
to reach sixteen marks, five would give price ten, and four
would give the [excluded 20-mark case](Zero-Flags.md#two-further-consequences-of-the-same-replay).

* With two flagged axes the unflagged sizes are $4,4,0$.
  Each live one has size at least four by
  [width at sixteen](Flag-Equality.md#four-marks-on-each-live-axis)
  and there cannot be two absent axes. Indeed the two folded
  flags of a flagged axis force two marks in each other
  direction except possibly one, the direction joining the
  two flags when adjacent. This is the
  [opposite-pair boundary](Matching-Squares.md#the-boundary-of-the-opposite-pairs).
* With three flagged axes each flag pair is nonadjacent
  and the two unflagged sizes are $3,3$ by the
  [18-mark calculation](Zero-Flags.md#the-18-mark-slab).

Thus two price-twelve slabs sharing the same pair of folded
flags in some direction cannot have one of each kind. Nor
can both have sixteen marks. They would need the same absent
direction, impossible since all original marks are retained
and every original direction has at least two marks by
the [singleton bound](Checkerboard-Slabs.md#the-bound).

In a tight projection with **both** prices twelve, the original
flags of a transverse axis $j$ either all group in twos and
vanish or all group singly and project to one and the same slab.
Indeed two flags in a group require all four original marks.
Retaining the two flags would decrease the price. Losing both
leaves unflagged marks on both sides, excluding any projected
flags in the whole axis by price equality. An original single
flag in a group gives exactly one projected flag, with an
original mark left unflagged on the other side. That other
side can have no flags in this axis. This also proves the
absence of any new two-sided flags on $j$ whenever $t_j>0$.

## Two flags at 29 and up to four at 28

If any flag count is odd, the sum of the $u_i$ is at most
$6(m-25)+1$, and at most $6(m-25)$ when two or more are odd.
These bounds exclude $m=28$, $F=3,4$ and $m=29$, $F=2$
in the odd-count cases by $\sum u_i=m-2F$. Hence only the
following profiles remain, with all unlisted axes flag-free.

1. At 29 one axis has two flags.
2. At 28 one axis has four flags.
3. At 28 two axes have two flags each.

First suppose a flag-free direction $v$ has size $m-24$.
Projecting along it is tight with both prices twelve.
Each originally flag-free transverse direction $h$ gaining
flags has exactly two per slab and four original marks.
Indeed $s_h\le m-24\le5$, each group uses two marks, and
any remaining marks would be unflagged extras.

Consider cases 1 and 3. Let $k$ axes gain flags in both
slabs. Each originally flagged axis contributes to at most
one slab and there are at most two such axes. Thus $k\ge1$
and the slabs must both have 18 marks by the shared-pair
observation. An originally unflagged transverse direction
cannot stay unflagged, since it would need at least six
original marks for the two sizes three. This rules out
case 1 with four such directions. In case 3 all three
gain flags, so both originally flagged axes must group
their original flags in twos along $v$. Each of the four
originally flag-free axes has size four. Repeat with any
of them in place of $v$. Two distinct folded flags cannot
pair together in two different directions.

In case 2 call the flagged axis $j$. If its flags group in
twos, they vanish and the same shared-pair argument rules
this out as in case 1. Otherwise all four project to one
slab. The other slab has at least four unflagged $j$-marks,
so it must have sixteen marks. Its absent axis is different
from $j$, and another unflagged axis different from $j$
has four marks there. This last axis would need at least
two marks in the opposite slab by a shared pair of flags,
whose only possible zero boundary direction is the absent
axis. The original size is at most four, a contradiction.

It remains to handle cases without such a $v$.

* In case 2 the five flag-free sizes would be at most three,
  with at most twelve marks in the flagged axis. The total
  is less than 28.
* In case 1 the flagged axis has nine marks and all others
  have four, since their maxima now sum to 29. Projecting
  along the flagged axis gives both prices twelve. The
  [two-boundary argument](Few-Flags.md#the-cube-inequality)
  gives combined price at most four per transverse axis,
  impossible.
* In case 3 both flagged axes have eight marks and all
  others have three. Projecting along a flagged axis is
  tight with both prices twelve. The other flagged axis
  has combined price at most its original eight by the
  grouping observation. Each of the four remaining axes
  can have at most two flags per slab, since each flag
  group needs at least one of its three original marks
  and the count is even. To reach total price 24 all four
  must thus be flagged in both slabs. This would make the
  last axis pay four in each slab. It is therefore unflagged,
  giving the impossible 20-mark case.

## A single flag at 30

The [single-flag theorem](Single-Flag-Tight.md#result) also
covers 31 marks. We give a geometric argument at 30.

Write $j$ for the sole flagged direction. Then $s_j\le8$ and
every other size is at most five. If $s_j=8$, projecting
along $j$ gives both prices twelve. Every other direction
has at most two projected flags per slab, since each group
needs two original marks except for at most one group needing
one, and the count is even. A price gain requires exactly
three original marks and gains just one. The five original
sizes sum to 22, so at most one can be three. This cannot
supply the required gain of two.

Thus $s_j\le7$, and some other direction $v$ has size five.
Project along any such $v$. The combined price is 25, since
the odd transverse flag count forbids 24. This is tight,
with one slab of price twelve and one of price thirteen.
The originally flag-free axes gaining flags have two flags
per slab and use four original marks in those groups. A fifth
mark can be left in the price-thirteen slab. The original
flag in $j$ projects to one slab. The price-twelve slab
can have at most two $j$-flags by evenness, since it can
have the original flag and at most two new ones, each
requiring two vertical marks. Moreover $j$ is live in
both slabs by the original flag.

The price-twelve slab cannot have sixteen marks. Indeed at
least one of its two flagged directions would have its flags
in both slabs. Of its two live unflagged axes, at least one
is originally flag-free and has at most five original marks.
Four would be needed here and at least two in the other slab
by that shared pair, whose only possible exception is the
absent direction. Thus the slab $P$ of price twelve has 18
marks. At least two of its flagged directions are shared,
with nonadjacent flag pairs. Every originally flag-free
transverse direction remaining unflagged needs three marks
in $P$ and at least two in the other slab $Q$. Thus each
originally flag-free direction smaller than five has size
four and gains flags in every such projection.

## The graph of five-mark directions

Let $L$ be the originally flag-free directions of size five
and $H$ those of size four. Then $s_j=5+|H|$ and $|H|\le2$.
For $v\in L$ let $d_v$ be one if $j$ is flagged in $P$
when projecting along $v$, zero otherwise. When $d_v=1$
the original flag projects into $P$, since otherwise it
would leave a forbidden unflagged mark there. Precisely one
additional $j$-flag group occurs. When $d_v=0$ the original
flag projects into $Q$ and no additional group occurs.

Use the ordinary square sums $c$ of the cube edge bits $g$.
For $v\in L$ its vertical bits may be set to zero by gauge.
Thus $c$ on squares involving $v$ gives the two quantities
$A,B'$ of the [repair table](Curl-Projection.md#the-repair-table-in-every-dimension)
on opposite lifts. In particular $c_{vj}$ has support of size
$1+2d_v$, since the group of the original single flag has
exactly one nonzero square sum. For any originally flag-free
transverse axis $w$, the support of $c_{vw}$ is precisely the
two opposite squares per new flag group. These descriptions
are independent of the gauge.

Join $v,w\in L$ if $c_{vw}$ is nonzero somewhere. Each vertex
$v$ has degree $3-|H|-d_v$, counting the flagged directions in
$P$. The following fact will also be useful for other profiles.

**Nonadjacent pairs force variation.** On each edge $vw$,
$c_{vw}$ has support four, in two antipodal pairs of squares
nonadjacent in the folded four-cube of coordinates outside
$v,w$. For every direction $a$ outside $v,w$ the derivative
$D_a c_{vw}$ is therefore nonzero on exactly four three-faces.
Indeed none of the four nonzero positions can be paired with
another one by this translation.

If $h\in H$, for each $v\in L$ there is exactly one $h$-mark
on each of the four nonzero $v,h$ squares and none elsewhere.
Toggle $g$ on those four marks. This kills $c_{vh}$ for all
$v\in L$ simultaneously, leaving all $c_{vw}$ on $L$ unchanged.
The three-face identity now implies $D_h c_{vw}=0$ for all
$v,w\in L$. So there are no edges, forcing $|H|=2$ and all
$d_v=1$. We return to the original bits for this case below.

Suppose $H$ is empty. The graph on five vertices has degrees
two or three. If all are two it is a five-cycle. Each edge has
a vertex adjacent to neither endpoint, so the three-face
identity again contradicts variation in that direction.
Choose a vertex $v$ of degree three. Thus $c_{vj}$ is supported
at just one position $p$ in the four-cube outside $v,j$.

The five $v$-marks contain two physical opposite pairs.
Indeed each of three neighbors $w$ requires two disjoint pairs
of $v$-marks, one in each of its new flag groups. The mark
positions in the five-cube outside $v$ in a given pair differ
by $\mathbf1$ or $\mathbf1+e_w$. With no physical opposite
pair, the matchings for two neighbors give an alternating
four-cycle as in [the five-mark argument](Zero-Flags.md#the-directional-counts).
The third displacement cannot join two vertices of that cycle.
With just one physical opposite pair, both its marks belong
to the same group for each $w$. Among the remaining three
marks each neighbor needs a pair at distance four, impossible
since three vertices in a five-cube cannot be pairwise at
distance four. This proves the claim. For each neighbor, the
two physical opposite pairs must occupy distinct groups and
each covers both nonzero squares of its group. The fifth
$v$-mark is unnecessary for these squares.

For each of the three neighbors $w$, use
$$
                D_j c_{vw}=D_w c_{vj}+D_v c_{wj}.
$$
The left support has size four and the terms on the right
have supports of size at most one and three respectively.
Thus there is no cancellation. In particular the three-face
through $p$ in direction $w$ has a nonzero $v,w$ square.
Project the two physical $v$-pairs by deleting $j$, yielding
two points of the folded four-cube outside $v,j$. After
deleting $w$, one of these two points must agree with the
class of $p$, since a mark of that physical pair lies on the
nonzero square. One point must therefore agree for two
different deletions. The kernels of the two deletions in
the folded four-cube intersect trivially, being generated by
different unit vectors. Thus the class of $p$ itself equals
that point. One of the two physical marks of the pair lies
on the unique nonzero $v,j$ square. We may remove the fifth
$v$-mark, as $t_v=0$. This contradicts
[the bound at 29](Few-Flags.md#the-cube-inequality).

## A boundary of fifteen vertices

We are left with $H=\{h_1,h_2\}$, $|L|=3$, $s_j=7$ and
all $d_v=1$. In the original bits, for any $v\in L$ we have
shown the following.

* Between two directions in $L$ all square sums vanish.
* Between $v$ and each $h_i$ there are exactly four nonzero
  squares and each contains exactly one original $h_i$-mark.
* Between $v$ and $j$ there are exactly three nonzero squares.

Each $h_i$ has two physical opposite pairs of marks by
[the three projections argument](Zero-Flags.md#the-three-large-axes).
Indeed a singleton in folded position would require another
such singleton in the translate by each of the three size-five
directions to form its two-mark group. These independent
translations have orbits of size eight, exceeding four.

Add to $g$ the indicator of the eight marks on $h_1,h_2$.
The opposite flags stay unchanged. This removes all square sums
between the $h_i$ and the size-five directions, by the second
bullet. The remaining $h_1,h_2$ square sums are invariant under
each of the three size-five translations by the three-face
identity. They are also antipodally invariant because neither
direction has flags. On the four coordinates outside $h_1,h_2$
these translations span the entire cube. Hence this square sum
is constant. It vanishes since at most eight of the sixteen
squares can meet a mark on those axes, and all other squares
were unchanged and zero.

We are left with square sums only on squares through $j$.
Their number is at most $3\cdot3+2\cdot4=17$. Indeed on
$j,h_i$ a nonzero square still needs an original $h_i$-mark,
and each of the four such marks is on only one of those squares.
No requirement about original $j$-marks on the modified squares
is used.

Move the odd constants to $j$ by a
[gradient change](Matching-Squares.md#proof). Integrate the
horizontal bits on the slab $x_j=0$, which is possible since all
its square sums vanish. Extend the resulting potential to the other
slab by antipodal symmetry. Its gradient agrees with the horizontal
bits there too since they have no flags. Subtracting it leaves only
a vertical bit $b$ on the five-cube of $j$-edges. There is exactly
one opposite pair with equal bits, since $r_j=b+Bb+1$ has exactly
one flag. Thus one level set of $b$ has size fifteen. Its edge
boundary is exactly the number of remaining nonzero square sums.

This boundary has size at least 19. For instance bound the
internal edge count of a $k$-set in dimension $d$ by splitting
on the last coordinate, giving the following calculation.

~~~python
e = [0, 0]
for d in range(1, 6):
    n = 2**(d-1)
    e = [max(e[a]+e[k-a]+min(a, k-a)
             for a in range(max(0, k-n), min(n, k)+1))
         for k in range(2*n+1)]
assert e[15] == 28 and 5*15 - 2*e[15] == 19
~~~

This contradicts the upper bound 17, finishing (1).
