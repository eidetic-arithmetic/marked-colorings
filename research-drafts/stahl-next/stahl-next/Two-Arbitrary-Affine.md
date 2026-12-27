# Two unrestricted directions among affine cube edges

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Color the edges of a hypercube by red and blue so that antipodal
edges have opposite colors. Suppose all directions except possibly
two are affine over $\mathbb F_2$, meaning that the color on
flipping a bit is an affine function of the other bits.
**There is a monochromatic geodesic to an antipode in each color.**
There is no restriction on interactions among the affine directions
or on the functions of the two exceptional directions beyond
antipodality.

Equivalently for our application, in **arbitrary** cube edge
colorings with all but one direction affine, there is either a
monochromatic antipodal geodesic or a single start admitting
one-switch antipodal geodesics in both orders of the colors. Indeed
the [antipodal extension](Affine-Edge-Paths.md#the-exact-obstruction-in-the-next-dimension)
adds one exceptional direction and preserves affineness in the
others. For an affine function the difference between its two
layers is constant.

In particular for [one empty matching pair](Affine-Edge-Paths.md#emptying-one-pair)
in the antipodal Johnson problem we may exempt **any one further
direction** from the affineness test. Its colors may be arbitrary,
and every other direction may depend on its bit. The conclusion
is a one-change geodesic, hence the exclusion of a marked saving.

## The symmetric graph

Assume dimension at least two and call the distinguished directions
$A,B$, with bits $a,b$. Collect the ordinary colors in a column
$$
                        c(x,a,b)=Vx+w+au+bv ,
$$
with $x$ on the ordinary directions only. Encode red by zero.
If $V_{ij}=1$ and $V_{ji}=0$, [contract the two ordinary directions](Affine-Edge-Paths.md#contracting-two-bits)
by imposing $x_i=x_j$. At their combined flip use the old $j$-color,
independent of both bits. In one of the two orders the $i$-edge
has this color too, so a monochromatic antipodal geodesic lifts.
The smaller coloring remains antipodal and has the same form on
ordinary directions. We may therefore take $V$ symmetric.

Regard $V$ as a graph. In a connected component $D$ the four layers
indexed by $(a,b)$ depend on no other ordinary directions. Write
$V_D$ for the corresponding principal matrix. The layers $(0,0)$
and $(1,0)$ will be enough to specify the edge functions, since
the other two follow by taking antipodes.

## Compressing components of odd size

Suppose $|D|$ is odd. There is a choice of starting bits $z$ on
$D$ such that **in each of the four layers** some geodesic
$z\to\bar z$ is monochromatic. Its order and color can depend
on the layer.

Indeed in layer $\ell$ with constant term $w_\ell$ prescribe a
constant color $p_\ell$ on this path. The target for
$V_Dz+L(\pi_\ell)$ is $w_\ell+p_\ell\mathbf1$ in the
[common order theorem](Common-Orders.md#the-theorem).
For the two specified layers choose $p_\ell$ so that each target
has sum $|E(D)|$ modulo two. Odd size permits this independently
in each layer. The theorem now gives a common start for both
paths. Their antipodes traversed backwards give paths from the
same start in the other two layers.

Restrict this component to $z,\bar z$, represented by one bit.
Use the indicated color for its flip in each layer. Every path
traversing the component in reverse can use the reverse order.
This contracts $D$ to a single direction, even when it already
consisted of one vertex.

## Compressing even sizes with all degrees even

Suppose $|D|$ is even and all degrees are even. Hold one ordinary
bit $i\in D$ fixed at zero, choosing $i$ so $D-i$ stays connected,
for instance a leaf of a spanning tree. For $D-i$ apply the same
two-target argument to layers $(0,0),(1,0)$ at this fixed bit.
Its size is odd. We obtain a common start $z$ on $D-i$ and a
monochromatic crossing of this block in each layer.

In either layer complementing **all** of $D$ preserves its edge
colors since $V_D\mathbf1=0$. Hence taking the complement within
$D$ and reversing the order gives a crossing $z\to\bar z$ also
at $x_i=1$. Full antipodes now give the other two layers at both
values of $x_i$. Thus $D$ contracts to **two** ordinary directions,
the bit $i$ and the combined bit of $D-i$. Keep the actual colors
of direction $i$ on this restriction.

In fact these two new directions are independent given the layer.
The combined bit uses the same color at both values of $x_i$ by
construction. The $i$-edge has the same color at $z,\bar z$ since
the degree of $i$ is even and $V_{ii}=0$. Thus this case too
leaves only individual bits.

All the contractions so far restrict the exceptional colors by
substitution, and the embeddings commute with complementation.
The compressed ordinary blocks are independent given $a,b$.
Their colors satisfy antipodality by construction, and expanding a
monochromatic geodesic changes each original bit exactly once.

## Even sizes with an odd degree

For any remaining component $D$ use just layer $(0,0)$. There is a
common start $z$ from which one can cross $D$ in **either** constant
color. Indeed the two targets are now $w_{00}$ and
$w_{00}+\mathbf1$. They have the same sum since $|D|$ is even,
and that sum is unrestricted since a degree is odd. Apply the
[common order theorem](Common-Orders.md#the-theorem).
The same conclusion holds from $\bar z$ by reversal and in the
layer $(1,1)$ by antipodality. We will never need to cross $D$
in either of the other layers.

To see why this suffices, apply the [two-direction test](Two-Directions.md#a-single-sequence-for-all-blocks)
to the compressed instance. We check it directly, with no finite
enumeration. For a remaining $D$ use the following rule in
**both** chains
$$
\begin{aligned}
 A_0&\longrightarrow B_0\longrightarrow A_0\longrightarrow B_1
                              \longrightarrow A_1,\\
 A_1&\longrightarrow B_1\longrightarrow A_1\longrightarrow B_0
                              \longrightarrow A_0 .
\end{aligned}
$$
Start the first at $z$, the second at $\bar z$.

* When the two successive subscripts agree, complement the block.
  In the [implication test](Two-Directions.md#implications-between-the-two-directions)
  this puts all of $D$ in $C$. The sorted path is required in
  layer $(0,0)$ or $(1,1)$ and can be monochromatic.
* When they differ, retain the block. This puts all of $D$ in
  $M$, requiring a red path after the first distinguished flip.
  This flip makes the two layer bits agree, so this too is
  possible.

Each chain complements the block three times. Thus its end is
exactly the prescribed start of the other chain.

Finally for any compressed individual bit the color depends only
on the layer. In the first two arrows of either chain the layers
immediately after the first distinguished flip are $(1,0),(0,1)$
in some order. Exactly one of those two layers has the bit red,
by antipodality. Retain the bit at that arrow and complement it
at the other three. The singleton red test thus works, and the
sorted test on one bit always works. Again the bit is complemented
three times in each chain.

Combining the block witnesses gives a literal implying its negation
and conversely under failure. This proves the theorem.
