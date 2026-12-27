# When the sign changes of an odd map are supported on stars

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Three ranks](Three-Ranks-Winding.md) ·
[Orienting a deletion](Central-Orientation.md)

## A cube lemma

Two-color a finite Boolean cube so that opposite
vertices receive different colors. Call an edge a
cut edge if it changes color. Assume that on **each**
cut edge at least one end has cut degree one.
Equivalently, the cut graph is a disjoint union of
stars and isolated vertices.

**The coloring is a dictator up to reversal.**

Call a vertex heavy if it has at least two cut edges.
If $x$ is heavy and $x^j$ has its color, then
$x^j$ is heavy. Indeed for each cut direction $i$
at $x$, the neighbor $x^i$ has no other cut edge,
so $x^{ij}$ has the opposite color from $x^j$.
Thus a monochromatic connected component contains
only heavy vertices or none.

If there is a heavy vertex, take any of its neighbors
across the cut. Its monochromatic component has no
heavy vertices, hence has internal minimum degree
at least $d-1$ where $d$ is the cube dimension.
It has size at least $2^{d-1}$, the entire color
class by opposition. Here we used the elementary
cube bound that any nonempty subgraph of minimum
degree $k$ has at least $2^k$ vertices, by splitting
on a varying direction and inducting. Because
opposition preserves cut degrees, neither color
can now have a heavy vertex, a contradiction.
Thus every cut edge has both ends of degree one.
Across each square through such an edge its
parallel edge is also cut. This propagates to
all edges of one direction and exhausts the cut.

## Transport on a band

Let $I,J$ be disjoint sets of $q$ points each.
For $1\le b$ and $t=q-2b\ge2$, take all choices
of $q$ points in $I\cup J$ having between $b$
and $q-b$ in $J$. Use edges given by one exchange,
and write $-x$ for the opposite choice. An
antipodal cube in the band is obtained by choosing
one point in each pair of a perfect matching,
with all corners in the band.

Suppose that at each vertex $x$ we have a nonzero
vector $F(x)$ in the plane with $F(-x)=-F(x)$.
Mark certain edges as switches, invariant under
opposition. Impose the following conditions.

1. Each triangle in the band has an even number
   of switches. After choosing signs at its
   vertices so that they differ precisely across
   switches, the three signed vectors lie in
   some open half-plane bounded by a line through
   zero.
2. On every antipodal cube in the band, each
   switch has an end incident to **no other**
   switch of that cube.
3. No switch joins two vertices of the lower
   rank $b$.

**These conditions are inconsistent.**

Take any of the cubes. Each square has a common
neighbor of its four corners in the band, allowing
a vertex outside the cube. Indeed take the two
exchanges and cross their arrivals for the two
unused intermediate choices. Their ranks sum
to the sum at the starting and ending corners,
and each is within one of the starting rank.
Thus at least one is in the band.

Consequently the switch parity on every square
is even by summing four triangle parities.
There is a sign assignment $\epsilon$ to the
cube vertices changing precisely on switches,
by transporting an initial sign and commuting
moves through squares. The signed vectors
$\epsilon(x)F(x)$ interpolate along each edge
without touching zero. Their winding around a
square is zero. Indeed the signs on that square
extend to the common neighbor by the triangle
parities and now each constituent triangle
has zero winding by condition 1.

By commuting moves all cube loops have zero
winding. But $\epsilon(-x)/\epsilon(x)$ is
constant by invariance of the switches. It must
be minus one, since otherwise the signed vectors
would be odd and a path to the opposite followed
by its antipodal image would wind an odd number
of times. Thus the cube lemma applies to the
signs. **Exactly one edge of each cube at
each vertex must be a switch.**

Fix a lower vertex $x$. Take any $t$ disjoint
exchanges removing points of $I$ and adding
points of $J$. They can be the mixed pairs of
a cube as above by pairing all remaining
points within pools. At $x$ all other directions
stay in the lower rank, so by condition 3 precisely
one of the $t$ exchanges is a switch. But in
the $(q-b)$ by $(q-b)$ array this would make
the sum of the switch indicators on every
matching of size $t$ equal to one. Any two
cells can be compared by extending them by
the same $t-1$ cells, since $q-b=b+t\ge t+1$.
Thus all entries are equal, impossible for
$t\ge2$.

## A label version

Give each choice at most one label, so that
neighbors cannot have different labels, and
every pair $x,-x$ has at least one labeled
member. For each such pair with only one distinct
label choose one of the members carrying it.
The choice must be unchanged when we interchange
the two sides. On the subgraph where $c$ is the
only label on the two sides, mark as switches
the edges on which this choice passes from the
first side to the second or conversely. These
are all the switches.

Then conditions 2 and 3 alone are inconsistent.
In particular one can require just that every
switch has an endpoint carrying a point marked
there, such that **all switches at that endpoint
move that point**, and that there are no switches
within the lower rank. The point condition implies
condition 2 since a matching has a unique pair
at a specified point.

For the proof give the labels plane vectors $v_c$,
any two linearly independent. Where both sides
have different labels $c,d$ use $F(x)=v_c-v_d$.
For one label $c$ use $\pm v_c$ according as
the first or second side was chosen. In any
triangle the labels on each side separately
use at most one name. If two names occur in
total, there is no switch and all three vectors
are nonzero nonnegative combinations of $v_c$
and $-v_d$. With one name in total, switching
signs along the switches makes all three vectors
identical. This proves condition 1.
