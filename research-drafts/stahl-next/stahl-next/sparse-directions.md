# Weighted directions and simultaneous collisions in trees

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Fix a perfect matching of $2k+2$ points, $k\ge2$. Keep just the
$k$-sets using at most one point per pair, with disjointness as
adjacency. Give the points arbitrary nonnegative integer weights
of sum $W$ supported on $t$ of the pairs. For any positive integer
$d$, the price of $d+e(S)$ is at least
$$
                              W+2d+2
$$
under **any** of the following conditions. Write $u=\lfloor t/2\rfloor$,
$v=t-u$.

1. $t\le 2d$, or $t=2d+1$ and $d\ge2$.
2. $t\ge2$ and $v+2\sqrt u\le2d+1$.
3. $t\ge2$ and some integer $a$, $0\le 2a\le u$, satisfies
   $$
          uv-2a(a+1)\ge (t-2d+1)(t-1-2a).
   $$

For $d\le k$ the usual Kneser upper bound with marked stars gives
equality, also for all $k$-sets on these points. In particular on the
full ground one may put the weights on **any $2t$ points** and choose
the matching accordingly. The second condition permits $4d-O(\sqrt d)$
weighted pairs in all ranks. For example the first condition gives
ten weighted points at $d=2$, the third gives twenty at $d=4$.

The [collision lemma](#simultaneous-collisions) applies to any list
of maps from a cube to trees. It gives one distribution on corners
where all maps have small mean displacement under opposition.
A [grid of paths](#using-both-diagonals-at-every-crossing) allows
the two-diagonal estimate to be averaged over just $2u$ starts.

## Palettes

Assume $W+2d+1$ names suffice. As in the
[matching reduction](paired-steps.md#the-two-diagonals-of-a-square),
equalize each pair at weight $s_i$ by adding stars and set
$$
        r=\sum_i s_i+d,\qquad N=2r+1,\qquad L_i=2s_i+1 .
$$
A choice of one point per pair is a cube vertex. Its incident names
can be extended to a palette complementary to that of the opposite
vertex. Across a step in direction $i$ the two palettes have intersection
of size at least $r-s_i$ and union of size at most $r+1+s_i$.
Their Hamming distance $D$ is at most $L_i$.

Call the $t$ distinguished directions paid and the others free.
Denote a paid choice by $\alpha$, its opposite by $\bar\alpha$,
a free choice by $x$, and its opposite by $-x$. Define
$$
 \begin{aligned}
    \delta_\alpha(x)
         &= D(P_\alpha(x),P_\alpha(-x))
          = N-D(P_\alpha(x),P_{\bar\alpha}(x)),\\
    b    &= t-2d-1 .
 \end{aligned}                                                   \tag{1}
$$
The sum of edge bounds on a paid path using all paid directions
once is $N+b$. In particular $b+\delta_\alpha\ge0$.

Along a free edge, either the palette stays fixed or the two palettes
are related by inclusion, with sizes $r,r+1$. For each fixed $\alpha$
the resulting map on free choices lifts to a finite tree, edges
mapping to edges or points. Indeed the two-level inclusion graph
has no circuits of length less than six. Each square walk reduces
to a point by backtracking, and any two cube walks with common
ends are related by square moves and backtracks. Hence the reduced
walk from the image of a fixed root gives the required lift. Use
only the finite subtree visited. Hamming distance between palettes
is at most tree distance between lifts.

## Simultaneous collisions

Let $F_1,\ldots,F_l$ be maps from the vertices of a cube to vertices
of finite trees with unit edges, $l\ge1$. Each edge may move each
image by at most one. There is a probability distribution on vertices
$X$ such that
$$
              \mathbb E\,d(F_i(X),F_i(-X))^2\le 2l
                      \qquad(1\le i\le l).                     \tag{2}
$$
Moreover some vertex has mean of the $l$ distances **strictly**
below $\sqrt{2l}$.

We may enlarge the cube to dimension $q\ge2l+1$ by replacing one bit
by the product of an odd number of sign bits. This substitution
commutes with opposition and takes edges to edges. The zero-dimensional
case is immediate, taking opposition to be the identity.

For $p\in[0,1]^q$ draw independent bits, with probabilities $p_j$ of
one. Take the barycenter of the resulting distribution of $F_i(X)$
in the geometric tree, minimizing mean squared distance. This point
exists by compactness, is unique by strict convexity on each path,
and depends continuously on $p$ by uniqueness. Strict convexity follows
since the distance to a fixed point along a path, in arclength, is
a constant plus the absolute distance to its projection.

Draw each tree in the plane without crossings. Take the $l$ differences
of barycenters for $p$ and $1-p$ in these drawings. The resulting map
to $\mathbb R^{2l}$ is odd under $p\mapsto1-p$. It has a zero with
at most $2l$ coordinates of $p$ in $(0,1)$. To see this, take $q$ real
linear forms on $\mathbb R^{2l+1}$, any $2l+1$ independent. On the unit
sphere divide their values by the $(2l+1)$-st smallest absolute value,
which is strictly positive. Clip each result to $[-1,1]$ and use it as
$2p_j-1$. This gives a continuous equivariant map into the desired
skeleton, so Borsuk–Ulam applies.

At this $p$, for each tree let $z$ be its common barycenter.
For either of the two distributions on this tree,
$$
            \mathbb E\,d(F,z)^2
                \le\sum_j p_j(1-p_j)\le l/2.                   \tag{3}
$$
Here is a proof that also controls equality. Map each branch from
$z$ onto a ray in the plane, sending points to their distances from
$z$. This never increases distances. Give a branch weight equal to
its contribution to $\mathbb E\,d(F,z)$. No weight exceeds the sum
of the others, by the one-sided derivative of mean squared distance
along the branch at $z$. Thus the rays can be chosen so that the
resulting planar vector $V$ has mean zero. Indeed segments of these
lengths form a closed polygon, allowing degeneracies. The possible
lengths of a sum of vectors of given lengths form the interval from
the positive part of the excess of the largest over the rest to the
sum of all lengths, by induction and the triangle inequalities.

Now the variance of $V$ is bounded above by the sum of the mean
conditional variances in individual bits. In the orthogonal product
basis for the random bits each nonconstant term is counted once
on the left and once per bit in its support on the right. Each bit
contributes at most $p_j(1-p_j)$ by the edge bound. This proves (3).
Applying the triangle inequality through $z$ to $F_i(X),F_i(-X)$
and then $(a+b)^2\le2(a^2+b^2)$ proves (2).

If the mean of the $l$ distances were always at least $\sqrt{2l}$,
there would be equality throughout, by the mean-square bound. Every
distance would be $\sqrt{2l}$ throughout the support, with both distances
to its barycenter constant and equal to half that value. For $l=1$
this is impossible by integrality of vertex distances. For $l\ge2$,
equality in (3) requires $2l$ active bits, all unbiased, and $V$ must
be linear in their signs, with all coefficients nonzero. Its constant
norm would make those $2l$ coefficient vectors pairwise orthogonal
in the plane, by comparing the quadratic terms in the squared norm.
This is impossible, proving the strict bound.

Applied to any list of $l$ paid choices, this gives a free vertex
where the mean of the selected $\delta_\alpha$ is strictly below
$\sqrt{2l}$. When there are no free directions all the $\delta$ are
zero.

## Two paid paths in a rectangle

Take two paid choices $\alpha,\beta$ differing in $u$ positions,
$1\le u<t$, and write $v=t-u$. In each group of positions prescribe
an order. At a fixed free vertex form the rectangular array of
palettes obtained from $\alpha$ by flipping the first $i$ positions
of the first group and the first $j$ of the second, $0\le i\le u$,
$0\le j\le v$. Put
$$
                  A=b+\delta_\alpha,\qquad B=b+\delta_\beta .
$$
For each cell $(i,j)$, $1\le i\le u$, $1\le j\le v$, let $a_{ij}$
be the sum of its two direction bounds minus the distance on the
diagonal increasing both indices. Use $b_{ij}$ for the other diagonal.
By the [square estimate](paired-steps.md#the-two-diagonals-of-a-square),
$$
                    a_{ij}+b_{ij}\ge2.                          \tag{4}
$$
On any chain of cells strictly increasing in both indices, the sum
of the $a_{ij}$ is at most $A$. Indeed a monotone path from $(0,0)$
to $(u,v)$ can use those diagonals. A chain decreasing in $i$ and
increasing in $j$ similarly has sum of $b_{ij}$ at most $B$.

Use $u=\lfloor t/2\rfloor$, $v=t-u$. For each slope take the $t-1$
chains of cells on parallel diagonals, discarding the shortest $a$
at each end, where $0\le 2a\le u$. Each slope loses $a(a+1)$ cells.
Summing (4) over the cells retained for both slopes gives
$$
             (t-1-2a)(A+B)\ge 2(uv-2a(a+1)).
$$
Under condition 3 this forces $\delta_\alpha+\delta_\beta\ge4$
at every vertex. This contradicts simultaneous collisions for $l=2$.

## The initial range

When $t<2d$, (1) gives $\delta_\alpha\ge2$, contradicting the
collision lemma for $l=1$. Suppose $t=2d$. For two choices differing
in one paid direction use the rectangle with $u=1$, $v=t-1$.
If $\delta_\alpha+\delta_\beta\le3$ then $A+B\le1$, contradicting
(4) even for a single cell. This proves the result for $t\le2d$.

Suppose next $t=2d+1$, $d\ge2$. Here $A=\delta_\alpha$,
$B=\delta_\beta$. Use $u=d$, $v=d+1$. Suppose $A+B\le3$ and take
$A\le B$, interchanging the starting choices and reversing the first
order if necessary. If $A=0$, every $b_{ij}\ge2$, so $B\ge2d$.
If $A=1$, every $b_{ij}\ge1$, so $B\ge d$. Only $d=2$, $A=1$,
$B=2$ remains.

In this $2$ by $3$ array, the cells
$$
                   (1,2),\ (1,3),\ (2,1),\ (2,2)
$$
each lie in a two-cell chain for $B$. Thus $a_{ij}=b_{ij}=1$ on all
four. Define $H(i,j)$ at grid vertices as the sum of the direction
bounds on a monotone path to the vertex from $(0,0)$, minus the
Hamming distance from that corner. It is nondecreasing in each
index and ranges from zero to one. On each of the four cells it
is zero at the lower left and one at the upper right. On the other
diagonal the values differ, since $b_{ij}=1$ and Hamming distances
around a triangle sum to an even number. Cell $(1,3)$ gives
$H(0,2)=0$, so $(1,2)$ gives $H(1,1)=1$. Cell $(2,1)$ gives
$H(2,1)=1$, so $(2,2)$ gives $H(1,2)=0$, impossible. Thus again
$\delta_\alpha+\delta_\beta\ge4$ everywhere.

## Using both diagonals at every crossing

For condition 2, split $2u$ paid directions into two lists
$I_0,\ldots,I_{u-1}$ and $J_0,\ldots,J_{u-1}$. In each list form a
periodic path of choices $X_p$ and $Y_q$ respectively, by flipping
directions in cyclic order. Indices $p,q$ are taken modulo $2u$.
A shift by $u$ complements every bit of the list. Write $(p,q)$
for the paid choice $(X_p,Y_q)$, with a fixed value of the remaining
paid bit if $t$ is odd.

Consider all cells with lower corner $(p,q)$, using the four choices
indexed by
$$
              (p,q),\ (p+1,q),\ (p,q+1),\ (p+1,q+1).
$$
Each uses two directions $I_{p\bmod u}$, $J_{q\bmod u}$. Retain just
$0\le p<u$ and all $q$ modulo $2u$. For each of the two slopes order
the cells into paths using the corresponding diagonal, moving right
one unit in $p$ and up or down one in $q$. For each initial $q$
there is one path per slope, of $u$ diagonals. Each path flips every
listed direction exactly once. If $t$ is odd append a single flip
of the last paid bit.

The two paths starting at any given $(0,q)$ have identical ends.
There are only $2u$ starts, but the $4u$ paths together take both
diagonals of each of the $2u^2$ retained cells once. By (4) their
mean saving against the sum of edge bounds is at least $u$. By (1)
the mean of $\delta_\alpha$ over the $2u$ starts must be at least
$$
                           u-b=2d+1-v .
$$
At some free vertex this same mean is strictly less than
$\sqrt{4u}$ by the collision lemma. This proves the stated bound.
