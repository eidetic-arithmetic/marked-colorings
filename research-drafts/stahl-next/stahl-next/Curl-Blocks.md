# A sharp cube bound from the connected components of the curl

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Arbitrarily many components

On a cube let $B$ denote opposition, $D_i$ the binary difference
in direction $i$, $g_i$ bits constant along $i$-edges, and $p$ a
vertex bit. Mark each edge with
$$
                    r_i=g_i+Bg_i+D_i p=1
$$
and, on each square with $c_{ij}=D_jg_i+D_ig_j=1$, at least one
edge of each of its directions. Form a graph on the directions,
joining $i,j$ when $c_{ij}$ is nonzero somewhere.

**If each connected component has at most five directions or is
a star of arbitrary size, then the number of marks is at least
the number of opposite vertex pairs with different values of
$p$.** A graph consisting of many disjoint triangles and large
stars is allowed. The graph here uses ordinary square sums, so
the hypothesis is directly testable on the edge bits.

In the [matching problem](Matching-Squares.md#curl-and-removing-a-flag)
take $p(x)=\sum_i\delta_i x_i$ in zero-one coordinates with odd
coefficient sum. The conclusion is then the sharp $2^{n-1}$
in every dimension $n$. One whole direction attains the bound.
For general $p$ the flags can differ on opposite edges.

## Partial parity on an ordinary star

We strengthen the [ordinary star argument](Curl-Cut.md#an-ordinary-curl-star)
to the partial assertion. Suppose all nonzero square sums use a
direction $v$. Integrate the horizontal bits separately on the two
slabs normal to $v$ to obtain a vertex bit $q$. Replacing
$g$ by $g+Dq$ and $p$ by $p+q+Bq$ preserves all tests and all
opposite disagreements. Now only the vertical edge bits $h$
remain. Write $p_0,p_1$ for the new slab restrictions, and use
a bar for opposition in the reduced cube.

Let $S$ be the reduced vertices corresponding to marked vertical
edges. Then $S$ meets each edge of $\partial h$, where $\partial$
denotes the set of changing undirected edges. Moreover
$$
              h+\bar h+p_0+p_1=0\qquad\text{outside }S .
$$
The horizontal marks number at least
$$
  L=|\partial p_0|+|\partial p_1|+
       |\partial h\setminus(\partial p_0\cup\partial p_1)|.
$$
Indeed the first two sets are required in their respective slabs
by their flags. Each remaining change of $h$ requires its own
horizontal edge by the square test.

Choose $a$ minimizing $|\partial p_a\setminus\partial h|$, set
$F=h+p_a$ and put $O=\{x:F(x)\ne\bar F(x)\}$. Since the boundary
of a binary sum is the symmetric difference,
$$
  |\partial F|+|\partial p_a|
    =|\partial h|+2|\partial p_a\setminus\partial h|\le L .
$$
Outside $O$ adjoining every vertex, and inside $O$ taking $S\cap O$
and at most one endpoint per edge of $\partial p_a$, gives a cover
of $\partial F$ containing all vertices of agreement. Hence by the
[Boolean boundary inequality](Axis-Star.md#an-arbitrary-boolean-function),
$$
                 |O|\le |\partial F|+|\partial p_a|+|S\cap O|.
$$
The opposite disagreements are counted once by the support of
$p_{1-a}+\bar p_a$ on the reduced cube. Outside $S$ this bit equals
$F+\bar F$. Its support therefore has size at most
$|O|+|S\setminus O|\le L+|S|$, as claimed.

## How the partial bound combines

Partition the directions into blocks with no nonzero cross square
sums. Suppose the partial assertion holds in each block for the
internal curls and **every** vertex bit. We prove it for the
whole cube. This extends the [two-block argument](Curl-Cut.md#separating-a-solution-into-two-blocks)
to arbitrary vertex bits and any number of blocks.

For $i,j$ in one block and $k$ outside it,
$D_k c_{ij}=D_i c_{jk}+D_j c_{ik}=0$. Thus each internal curl
is independent of the outside coordinates. In each block restrict
the edge bits to one slice and extend them constantly in all other
coordinates. The combined list has the original curl, so its
difference from the original list is $Dq$ for a vertex bit $q$.
Indeed a path integral is unchanged by adjacent exchanges of
directions and by cancellation of consecutive equal steps. Make
the same simultaneous change of $g,p$ as in the star argument.

In any slice of a block $I$, the new $g_i$ for $i\in I$ have
$Bg_i=B_Ig_i$, where $B_I$ flips just that block. Thus the flags
are exactly the partial flags with the new $p$ restricted to this
slice. Summing the block bounds over every slice and block gives
$$
        m\ \ge\ \frac12\sum_I\sum_x [p(x)\ne p(B_Ix)].
$$
Start at $x$ and flip the blocks one after another in a fixed
order. If $p(x)\ne p(Bx)$ then at least one step changes $p$.
For each step its starting corner runs bijectively over the cube
as $x$ varies. Summing over $x$ proves the required bound. In
particular a mixed dependence of $p$ on several components costs
nothing in the reduction.

Apply this with the connected components, using the
[small-dimensional partial bound](Curl-Cut.md#partial-antipodal-parity)
and the star result above. More generally, any failure of the
partial assertion in any dimension gives a failure on a connected
component in one slice after the change of potential. Such a
component has at least six directions and two vertex-disjoint
interacting pairs. Indeed a connected graph in which every two
edges meet is a star or a triangle.
