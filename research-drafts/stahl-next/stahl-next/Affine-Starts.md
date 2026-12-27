# Linear identities on monochromatic starts

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The exact affine span with one transversal path

Fix a matching on $2n$ points. Give the middle layer arbitrary
binary colors. Write $f(x)$ for the colors on the transversal
cube, and suppose this restriction is quadratic with polar
matrix $V$. Let
$$
       D_f(x)=f(x)+f(\bar x)=c+(V\mathbf1)^\top x .
$$
Call a transversal start successful when a monochromatic
geodesic to its complement exists, allowing mixed pairs.

Assume at least one successful start has a path staying on the
transversals. Then **the affine span of all successful starts
is exactly $D_f=0$**. It suffices to include paths having at
most one vertex outside the cube.

First consider only the starts $G_f$ of paths staying in the
cube. For every component $C$ of $V$ put $d_C=V1_C$. We claim
that the affine identities on $G_f$ have linear parts exactly
in the span of the $d_C$. Indeed the color difference under
flipping $C$ has linear part $d_C$, and it vanishes on $G_f$
by additivity across components.

Conversely suppose $a^\top x$ is constant on $G_f$. By the
[insertion construction](Rank-Contact.md#a-bound-from-one-family-of-orders),
for every order $\pi$ with
$$
          P=\ker A_\pi^\top,\qquad
          P\cap\ker V=K_V\cap\ker V,
$$
the set $G_f$ contains a translate of $(VP)^\perp$.
Here $A_\pi$ is the insertion matrix and $K_V$ is the
component-constant space. Thus $a\in VP$. Take $v$ with
$Vv=a$. Apply the
[isotropic order lemma](Common-Orders.md#increasing-rank-on-an-isotropic-subspace)
to $U=\ker V+\langle v\rangle$, totally isotropic since $V$
is alternating. This gives an order with $P\cap U=K_V\cap U$.
It satisfies the required condition on $\ker V$. A preimage
of $a$ in this $P$ belongs to $U$, hence to $K_V$. This proves
the claim.

Now take any two components $C,C'$ with $d_C,d_{C'}$ nonzero.
By the [order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
we may prescribe one change in each of these components and
none on the others. Pause both just before the changes. The
two changing bits at the pause have checkerboard colors, and
by independent reversal of the two component paths either
orientation of each bit can be chosen while keeping all other
choices at the pause fixed. Use a single intermediate vertex
with one matching pair full and the other empty. Orient the two
bits so the two opposite corners traversed have its color, then
finish by the remaining zero-change segments.

The resulting successful start has flip difference one on
$C,C'$ and zero on every other component. Therefore any affine
identity on the enlarged set of starts must use the same
coefficient on $d_C,d_{C'}$ for every such pair. Since their
sum over all components is $V\mathbf1$, this proves the
affine span statement, including when fewer than two of the
vectors are nonzero.

## Consequences with six outside points

In the [six-point setting](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum),
suppose there is no one-change geodesic, and a row $R$ is
quadratic on the transversal cube with $G_{f_R}$ nonempty.
Write $D=D_{f_R}$.

* $D$ is nonconstant.
* On any other row $T$ quadratic on the transversal cube,
  $D_{f_T}$ is either zero or $D$.
* Every sum of row colors and a constant that is affine in
  the choice bits and vanishes at all successful starts of $R$
  is either zero or $D$.

Indeed equation (5) of the rank comparison applies at every
successful start of $R$, so all $D_{f_T}$ vanish there by
applying it also at the complementary start. The span theorem
gives the last two assertions. If $D$ were constant it would
be zero. A monochromatic path within the cube could then be
rotated to start at each of its vertices, appending a
complemented prefix, since $f_R$ agrees at complements. Equation
(5) would give monochromatic paths in every other row from the
same start, a contradiction.

In particular for a cubic in the point indicators, at every
$x$ with $D(x)=0$ the colors $T\mapsto f_T(x)$ on the six
points are **affine in the indicators of the triple**. To see
this, sum over the four triples of any square of disjoint
exchanges. This sum is affine in $x$ by degree and vanishes at
all successful starts of $R$ by (5). The span theorem makes it
zero throughout $D=0$. Thus all disjoint second differences
vanish there, which gives the point-label description by the
[balanced-layer observation](Quadratic-Paths.md#comparing-the-graphs-of-different-matchings).
