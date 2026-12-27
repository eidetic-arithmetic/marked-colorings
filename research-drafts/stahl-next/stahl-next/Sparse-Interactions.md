# The sharp cube bound at girth eight

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Use the [cube support conditions](Axis-Star.md#the-cube-theorem).
On the $n$-cube let $D_i$ be binary difference in axis $i$,
let $B$ reverse every bit, and use bits $f_i$ constant on
$i$-edges and constants $\delta_i$ with odd sum. Require

* $r_i=f_i+Bf_i+\delta_i$ is supported where both the
  $i$-edge and its opposite are marked,
* $a_{ij}=D_j f_i+D_i Bf_j$ is supported on squares with a
  marked $i$-edge and a marked $j$-edge on the opposite square.

Join axes $i,j$ when $a_{ij}$ is nonzero somewhere. This is
symmetric since $a_{ji}=B a_{ij}$. **If this graph has no
cycle of length less than eight, at least $2^{n-1}$ edges are
marked.** In particular all forests are allowed. Marking an
entire direction as in the star example shows sharpness.

Write $N_i$ for the neighboring axes, $\mu_i$ for the fraction
of marked $i$-edges and $Q_{ij}=\Pr(a_{ij}=1)$ under uniform
bits. Our target is $\sum_i\mu_i\ge1$. Always
$$
        \mu_i\ge\Pr(r_i=1),\qquad
        \min(\mu_i,\mu_j)\ge Q_{ij}/2.                          \tag{1}
$$
A square has two edges of each direction, and the opposite
square is uniform as well.

## Differences on nonedges

On a nonedge $ij$ set
$$
          b_{ij}=D_jr_i=D_i r_j=D_j f_i+D_i f_j ,
$$
using $D_j f_i=B D_i f_j$. If any $b_{ij}$ is a constant one,
then $\mu_i,\mu_j\ge1/2$. More generally
$2\mu_i,2\mu_j\ge\Pr(b_{ij}=1)$.

For any set of axes $S$ write $D_S$ for the product of its
difference operators, and let $v_i=D_{S\setminus\{i\}}f_i$
for $i\in S$. Along each edge of the **complement** graph
on $S$ we have $v_i=Bv_j$. Thus on each connected component
of this complement, the functions $v_i+Bv_i$ are equal,
and they vanish if the component has an odd cycle.
For a nonedge $ij$ within $S$,
$$
              D_{S\setminus\{i,j\}}b_{ij}=v_i+Bv_i.             \tag{2}
$$

Suppose $|S|\ge4$. If the complement is disconnected, its
components must be a singleton and the remaining points.
Indeed three components would give a triangle in the original
graph, and two of size at least two a four-cycle. The singleton
is adjacent in the original graph to all others, so the others
form a clique in the complement. Hence (2) vanishes in this
case. If the complement is connected and (2) is nonzero, the
complement is bipartite, so $S$ is covered by two original
cliques, each of size at most two. Consequently $|S|=4$ in
this case. The original graph on these four axes contains
two disjoint edges. They form its unique perfect matching,
since a second would give a four-cycle.

### Quadratic differences

Expand in multilinear polynomials over $\mathbb F_2$.
By (2) the $b_{ij}$ have degree at most two. Mark a pair of
disjoint graph edges on four axes $S$ as associated if (2)
is one for any nonedge in $S$. The preceding argument shows
that these are exactly the possible nonzero quadratic
coefficients, indexed by the unique perfect matching of $S$,
with the same value at **all** its nonedges.

Suppose such a quadratic coefficient occurs. Let $V$ be the
union of the supporting four-sets $S$. For each triple the
number of these sets containing it is even. Indeed take a
nonedge $ij$ of the triple and write $k$ for the third point.
The sum in question is the sum of coefficients on $x_k x_l$
as $l$ varies in $b_{ij}$. It vanishes by comparing the
linear coefficient at $x_k$ in $Bb_{ij}=b_{ij}$.

The graph induced by $V$ has minimum degree at least two.
Every vertex lies in a supporting four-set and must have a
neighbor there by the perfect matching. If $i$ has only one
neighbor $k$, every supporting four-set containing $i$ must
use $k$. Removing $k$ from any one of these sets gives a
triple with exactly one completion, a contradiction.
A cycle in $V$ thus forces $|V|\ge8$ by the girth hypothesis.

Each $i\in V$ has some nonedge $ij$ on a supporting four-set,
since the complement there is connected. Thus $b_{ij}$ has a
quadratic coefficient one, so it takes value one on at least
one quarter of the cube by varying those two bits. Consequently
$\mu_i\ge1/8$, proving the theorem in this case.

### Linear differences

Now suppose all $b_{ij}$ are affine. If any is nonconstant,
let $V$ be the endpoints of all nonedges with nonconstant
$b_{ij}$. Each such axis has $\mu_i\ge1/4$. In fact $V$
has at least four points. A nonconstant $b_{ij}$ has an
even positive number of linear coefficients by antipodal
invariance. For each such $x_k$, (2) on the triple shows $k$
must be adjacent to $i$ or $j$, since a triangle in the
complement would force zero. Moreover if $k$ is not adjacent
to both, the complement on the triple is connected and (2)
at the other nonedge puts $k$ in $V$. Since $i,j$ have at
most one common neighbor, $|V|\ge3$.

If $|V|=3$, name its points $i,j,k$ with $D_k b_{ij}=1$
and $k$ adjacent to just $i$. Then $D_i b_{jk}=1$ as well.
To give each of $b_{ij},b_{jk}$ a second linear coefficient,
there must be a common neighbor of $i,j$ and one of $j,k$.
They are distinct by the triangle exclusion and give a
five-cycle together with $i,j,k$. This is impossible.

It remains to handle $b_{ij}=0$ on all nonedges.

## Separating the functions at the axes

Expand the functions as multilinear polynomials over
$\mathbb F_2$. For a nonempty set of axes $S$, look at the
coefficients of the monomial on $S\setminus\{i\}$ in $f_i$
for $i\in S$. Two different coefficients imply adjacency by
the nonedge identity. Thus the two classes of coefficients,
if both present, form a complete bipartite subgraph. One class
has size one since a four-cycle is excluded.

Put the common or majority coefficient into a polynomial $p$
as the coefficient on $S$, breaking two-way ties arbitrarily.
Doing this for all $S$ gives
$$
                    f_i=D_i p+h_i(x_{N_i}).
$$
Indeed each exceptional coefficient left in direction $i$ has
all other axes of its monomial adjacent to $i$.

Write $q=p+Bp$. For nonadjacent $i,j$ we have
$D_iD_j q=a_{ij}=0$. Thus every monomial of $q$ is supported
on a clique, and the absence of triangles gives
$$
            q=q_0+\sum_i \gamma_i x_i
                +\sum_{ij\text{ edge}}\lambda_{ij}x_ix_j .
$$
Since $Bq=q$, the edges with $\lambda_{ij}=1$ have even
degrees at every vertex. Substitution and addition of suitable
linear functions to the $h_i$ now give
$$
 \begin{aligned}
 r_i&=h_i+Bh_i+c_i+\sum_{j\in N_i}\lambda_{ij}x_j,\\
 a_{ij}&=D_j h_i+D_i Bh_j+e_{ij}, \qquad j\in N_i,             \tag{3}
 \end{aligned}
$$
where $e_{ij}=e_{ji}$ are constants and
$$
                      p_{ij}=\Pr(D_j h_i=1)\le1/2 .
$$
Before these additions $c_i=\delta_i+\gamma_i$ and
$e_{ij}=\lambda_{ij}$. Adding $x_j$ to $h_i$ toggles just
$c_i$ and $e_{ij}$ among the constants. Hence if all the
$\lambda_{ij}$ vanish, antipodal invariance of the affine $q$
gives
$$
                        \sum_i c_i+\sum_{ij}e_{ij}=1
                              \quad\text{in }\mathbb F_2.      \tag{4}
$$

The derivatives in the formula for $a_{ij}$ are independent
because $N_i\setminus\{j\}$ and $N_j\setminus\{i\}$ are
disjoint. Therefore, for $p=p_{ij},p'=p_{ji}$,
$$
           Q_{ij}\ge p+p'-2pp'\ge\max(p,p').                  \tag{5}
$$

### A nonzero quadratic term already suffices

If $\lambda_{ij}=1$, then $D_jr_i=1+D_jh_i+BD_jh_i$.
Thus $2\mu_i\ge1-2p_{ij}$, and similarly in the other
direction. If $\mu_i+\mu_j<2/5$, it follows that
$s=p_{ij}+p_{ji}>3/5$. By (5) and $s\le1$,
$$
       \mu_i+\mu_j\ge Q_{ij}\ge s-s^2/2>2/5,
$$
a contradiction. A nonempty graph of even degrees supplies
a cycle of at least five edges. Summing this edge bound on
the cycle proves the theorem. We may therefore assume (4)
from now on.

## A vertex constant equal to one

We need the following variant of the
[Boolean boundary bound](Axis-Star.md#an-arbitrary-boolean-function).
Let $h$ be Boolean on a $d$-cube with
$\Pr(D_jh=1)\le1/2$ in every direction. Let $g$ differ from
$h$ by an arbitrary affine bit. Suppose a set $S$ contains
all vertices with $h(x)=h(-x)$ and meets every changing edge
of **$g$**. Then
$$
                     |S|+|\partial\{g=1\}|\ge2^d.             \tag{6}
$$

To prove this, put $P=\{x:h(x)=1,h(-x)=0\}$, $N=2^d$ and
$W,L,M$ as in the [matching proof](Axis-Star.md#proof-of-1).
We have $|\partial\{g=1\}|\ge|\partial\{h=1\}|\ge |\partial P|$
since complementing a derivative of $h$ cannot decrease
its weight. Thus the result holds if $L\ge2W$, including
$d=0$. Otherwise $L+M\ge1+W$. In a direction $j$ attaining
$M$, if $D_j g=D_j h$ the original matching proof gives at
least $N(W+M-1)/2$ changing edges with both endpoints in
$P\cup(-P)$.

If the derivative was complemented, write $p=\Pr(D_jh=1)$.
Among the parallel edges, the fraction with both endpoints
in $P\cup(-P)$ and $h$ equal at them is at least $W-p$.
Indeed the fraction of edges with only one endpoint in this
union contributes half its weight to the vertex density $W$,
and also half to $p$, by pairing opposite edges. Those
internal edges with differing values contribute equally
to both counts. The remaining edges outside the union can
only increase $p$. Since the odd function
$1_P-1_{-P}$ is $h-Bh$ over the reals, $M\le p\le1/2$ by
taking half differences in direction $j$. Thus $W-p\ge W+M-1$.
Again the changing edges of $g$ require at least
$N(W+M-1)/2$ vertices of $S$ inside the union.
Adding the $N(1-W)$ vertices outside and the boundary bound
$NL/2$ proves (6).

Now take $i$ with $c_i=1$. Fix the bits outside $N_i$.
In (3) every $D_i Bh_j$ for $j\in N_i$ is then constant
because there are no triangles. Thus the $a_{ij}$ are the
derivatives on this slice of $h_i$ plus a single linear
function. The marked $i$-edges, viewed as vertices of the
slice, satisfy (6) by the support conditions on $r_i,a_{ij}$.
Averaging (6) over the outside bits yields
$$
                   \mu_i+\tfrac12\sum_{j\in N_i} Q_{ij}\ge1 .
$$
Apply (1). This completes this case.

## An edge constant equal to one

Finally all $c_i$ vanish, so by (4) there is an edge $ij$
with $e_{ij}=1$. Put $p=p_{ij}$, $q=p_{ji}$. We prove
$$
          \mu_i+\sum_{k\in N_i\setminus\{j\}}\mu_k
                          \ge Q_{ij}/2+(1-q)p.                \tag{7}
$$
The analogous sum at $j$ is disjoint since there is no triangle.
Adding the two inequalities proves the theorem, as
$Q_{ij}=1-p-q+2pq$.

Write $h_0(u),h_1(u)$ for the sections of $h_i$ at bit $j$,
with $u$ the other bits of $N_i$. Let $a\le b$ be their two
minority densities, naming the section of smaller minority
density $h_0$ without loss. By (1), (5) and
[the boundary estimate](Axis-Star.md#an-elementary-boundary-estimate),
$$
   \sum_{k\in N_i\setminus\{j\}}\mu_k
      \ge \tfrac12\sum_{k\in N_i\setminus\{j\}}p_{ik}
      \ge \min(a,1/4)+\min(b,1/4).                            \tag{8}
$$
Indeed the middle expression is the average of the two
normalized section boundaries.

At $i$ we can strengthen (1) to
$$
                    \mu_i\ge Q_{ij}/2+
                                (1-q)(p-2a)_+/2.               \tag{9}
$$
For this fix the outside bits with $D_i Bh_j=0$, occurring
a fraction $1-q$ of the time. Now $a_{ij}=1+D_jh_i$.
The basic payment of one vertex per active $j$-edge therefore
takes place where $h_0(u)=h_1(u)$. At least a fraction
$(p-2a)_+$ of the $u$ instead satisfy
$h_0(u)\ne h_1(u)$ and $h_0(u)=h_0(-u)$, by the minority
bound. On each such pair of vertices $r_i=1$ at the vertex
in section 1. This requires another mark, proving (9).

The right side of (8) plus $(p-2a)_+/2$ is at least $p$.
If $a\ge1/4$ use $p\le1/2$. If $a<1/4\le b$ use
$a+1/4+(p-2a)_+/2\ge p/2+1/4$. If both densities are less
than $1/4$, the majority bits agree, since different majorities
would give $p>1/2$. Then $p\le a+b$.
Combining this estimate with (8) and (9) proves (7).
