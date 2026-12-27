# The sharp cube bound at girth five

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Use the [binary cube interaction equations](Sparse-Interactions.md#the-theorem)
in any dimension $n$. **If the interaction graph of axes has
neither triangles nor four-cycles, at least $2^{n-1}$ edges
are marked.** The one-direction example attains this bound.

We keep the notation of that proof. In particular $\mu_i$ is
the marked fraction in direction $i$. The argument from
[separation of the functions](Sparse-Interactions.md#separating-the-functions-at-the-axes)
onward already works at girth five. It remains to obtain
$\sum_i\mu_i\ge1$ whenever some
[nonedge difference](Sparse-Interactions.md#differences-on-nonedges)
$b_{ij}=D_jr_i=D_ir_j$ is nonzero.

## Linear case

A constant one already suffices. If all the differences are
affine, the [linear argument](Sparse-Interactions.md#linear-differences)
leaves just one extra possibility. Three axes $i,j,k$ cost
at least $1/4$ each. The pairs $ij,jk$ are nonedges, and
each has an additional common neighbor $m$ with $D_m b=1$ for
that pair. These two common neighbors are distinct and outside
the three axes.

For the pair $ij$,
$$
                 D_j a_{im}+D_i a_{jm}=D_m b_{ij}=1 .
$$
Indeed the two terms involving $Bf_m$ cancel. Since
$\Pr(D_j a_{im}=1)\le2Q_{im}$ and similarly at $j$,
$Q_{im}+Q_{jm}\ge1/2$. Thus $\mu_m\ge1/8$. The two extra
neighbors together supply the remaining quarter.

## Four-sets and the small supporting graphs

In the [quadratic case](Sparse-Interactions.md#quadratic-differences)
let $\mathcal H$ be the family of supporting four-sets and $V$
their union. We recall what uses only the absence of triangles
and four-cycles. Each four-set in $\mathcal H$ has a unique
perfect matching of graph edges. For every nonedge $ij$ the
coefficient of $x_k x_l$ in $b_{ij}$ is one exactly when the
four points belong to $\mathcal H$, and $b_{ij}$ has degree
at most two. Every triple belongs to evenly many members of
$\mathcal H$. The induced graph on $V$ has minimum degree at
least two and $\mu_i\ge1/8$ for every $i\in V$. We may assume
$|V|\le7$.

The induced graph is a cycle of length five, six or seven, or
two vertices joined by three internally disjoint paths of
lengths $2,3,3$. Indeed take a shortest cycle. On at most
seven vertices it has no chord. A lone extra vertex
would need two neighbors on the cycle, giving a shorter cycle
or violating the girth. With two extra vertices the cycle
has length five. Each extra vertex can have at most one
neighbor there, so they must be adjacent to each other and
their attachments have distance two on the cycle.

### When the support is a cycle

In this case $\mathcal H$ consists of **all** unions of two
disjoint cycle edges. To see this, fix a cycle edge $ij$.
Consider those edges $kl$ on the remaining path with
$\{i,j,k,l\}\in\mathcal H$. At each interior vertex $k$ of the
path their number incident to $k$ is even, by the triple
condition on $i,j,k$. Indeed $k$ is adjacent to neither $i$
nor $j$, so the matching of any completion must use $ij$.
Thus the whole path or none of it occurs. The relation of
being disjoint connects the cycle edges, so the assertion
follows from nonemptiness.

Fix all bits outside $V$. For $ij$ a cycle edge,
**$a_{ij}$ is a quadratic on the remaining path, with exactly
the path edges as quadratic terms**. Indeed on four vertices
$S=\{i,j,k,l\}$ write $v_t=D_{S\setminus\{t\}} f_t$ as in
the nonedge calculation. Then
$$
                      D_kD_l a_{ij}=v_i+Bv_j .
$$
The complement on these four vertices is connected since
the original graph has maximum degree two and no four-cycle.
If it has an odd cycle, all $v_t$ are equal and invariant, so
the result is zero. Otherwise the two parts are the two
matched pairs by the clique size bound. In different parts
$v_i=Bv_j$. In the same part $v_i=v_j$, and the result is one
by the four-set calculation. Thus each such second derivative
is constant, equal to one precisely when $kl$ is a path edge.

On a cycle of length six or seven, restrict to four consecutive
vertices of the remaining path. The alternating matrix of the
quadratic terms on these four variables is nonsingular. Its
determinant modulo two counts perfect matchings modulo two,
and a four-vertex path has just one. A quadratic bit with this
property takes value one at least six times among its sixteen
inputs, regardless of the affine terms. Indeed the sum of its
signs has square sixteen. In the expansion of the square by
translation vectors, each nonzero translation gives zero by a
nonconstant linear part of the difference. Consequently
$Q_{ij}\ge3/8$, hence $\mu_i\ge3/16$ around the cycle, enough.

### The three paths

Label the two ends $0,1$ and the paths by their internal
vertices $2$ and $3,4$ and $5,6$ in that order. We use the
nonedge $01$. The quadratic part of $b_{01}$ has a nonsingular
principal four-by-four submatrix. Here is the full five-bit
check. Choose the supporting four-sets avoiding 0. The triple
condition on triples avoiding 0 determines all remaining
four-sets. Keep only families of matched four-sets covering
the seven points. Finally test for an odd number of perfect
matchings on some four points in the quadratic coefficient
graph. This determinant formula follows as well by pairing
permutations with their inverses, leaving only products of
disjoint transpositions since the diagonal vanishes.

~~~python
from itertools import combinations

V = set(range(7))
E = [(0,2),(1,2),(0,3),(3,4),(1,4),(0,5),(5,6),(1,6)]
W = {frozenset(e+f) for e,f in combinations(E,2) if not set(e)&set(f)}
off = [s for s in W if 0 not in s]
assert len(off) == 5
checked = 0
for mask in range(32):
    H = {s for j,s in enumerate(off) if mask >> j & 1}
    H |= {frozenset((0,)+t) for t in combinations(range(1,7),3)
          if sum(set(t) <= s for s in H) % 2}
    if not H <= W or set().union(*H) != V:
        continue
    checked += 1
    def b(i,j):
        return int(frozenset((0,1,i,j)) in H)
    assert any((b(i,j)*b(k,l) + b(i,k)*b(j,l) + b(i,l)*b(j,k)) % 2
               for i,j,k,l in combinations(range(2,7),4))
assert checked == 4
~~~

Thus $\Pr(b_{01}=1)\ge3/8$ by the sign argument. Since
$b_{01}=D_1 r_0=D_0 r_1$, each of $\mu_0,\mu_1$ is at least
$3/16$. Together with $1/8$ at the other five axes this
gives the bound.

## The five-cycle and its parity

Number the axes of the five-cycle modulo five. Fix all other
bits arbitrarily. For each cycle axis $i$, represent the
marked $i$-edges on this slice by a set $M_i$ of words on the
other four axes.

On these four bits $r_i$ has degree at most three and **every
cubic coefficient is one**. Indeed any three of these axes
include a nonneighbor $j$ of $i$, and $D_j r_i=b_{ij}$ has
the required quadratic coefficient since every four-set on
the cycle belongs to $\mathcal H$. In particular if $|M_i|\le3$,
the support of $r_i$ is exactly an antipodal pair of words
$p_i,\bar p_i$ within $M_i$. Its size is nonzero and even
by the degree bound. The sum on each three-bit slice is odd
by the corresponding cubic coefficient, so the two words
differ at each position.

For a neighbor $j$, write the remaining three axes as a path
$x,y,z$ with middle $y$. By the preceding computation,
$a_{ij}$ has quadratic terms $x y,y z$, writing the bits by
the same names. Its support must be covered by the projection
of $M_i$ omitting $j$. If $|M_i|\le3$ this support has exactly
two elements by the degree and parity argument again. These
two elements differ at $x,z$ and agree at $y$, by taking
the sums over each two-bit slice. The projection of the
antipodal pair alone cannot cover them. Thus $|M_i|\ge3$
for every $i$.

Suppose all five sizes are three. Let $q_i$ be the third word
in $M_i$. The support of $a_{ij}$ consists of the projected
$q_i$ and exactly one of the two projected antipodes.
Denote the selected antipode by $p_i+s_{ij}$, adding one bit
in every position. For each $i$,
$$
                         s_{i,i+1}+s_{i,i-1}=1.                \tag{1}
$$
Indeed put $d=q_i+p_i$. For $j=i+1$ the middle position
is $i+3$, giving $s_{i,i+1}=d_{i+3}$ and
$d_{i+2}=1+d_{i+3}$. For $j=i-1$ the middle is $i+2$,
giving $s_{i,i-1}=d_{i+2}$.

For a nonedge $ik$ the identity $D_k r_i=D_i r_k$
says that the projected antipodal pairs agree on the three
common positions. Let $l_{ik}=l_{ki}$ be the bit by which
$p_i,p_k$ differ uniformly there.

For an edge $ij$ with remaining path $x,y,z$ we claim
$$
                       s_{ij}+s_{ji}=l_{iy}+l_{jy}.             \tag{2}
$$
To verify this use
$$
                    a_{ij}+D_j r_i=a_{ji}+D_i r_j .
$$
The left side is supported on the projected $q_i$ and the
unselected projected antipode. They agree in their outer
positions $x,z$, with values opposite to the selected antipode.
The same description from the right proves that the two
selected antipodes agree in these outer positions. Both $i,j$
are nonadjacent to $y$. Comparison through $p_y$ now gives
(2).

Summing (2) over the cycle counts each nonedge bit twice, while
(1) makes the left side odd. This contradiction proves that
the five sets $M_i$ total at least sixteen on every fixed
outside slice. Averaging gives $\sum_{i\in V}\mu_i\ge1$,
as desired.
