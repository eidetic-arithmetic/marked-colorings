# Prescribing a tree before the moment test

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The fixed matching obstruction](Tree-Matching-Degree.md#the-obstruction) ·
[Winding determinants](Tree-Radius-Orders.md#the-phase-winding) ·
[Two exceptional radii](Tree-Two-Radii.md#perturbing-the-zero-equations)

## Any fixed matching and any tree on it

Put $n=2m$, $k=m-1\ge1$. Fix a perfect matching and use
the [torus of its exchange times](Tree-Matching-Degree.md#the-obstruction).
Thus the event at point one is numbered zero. Its chosen
point enters at time zero. In each other pair $E$ the
chosen point enters at time $t_E$ modulo two. Use the phases
$$
           z_E=e^{-2\pi i t_E},\qquad
           c_p=\pm i e^{-\pi i t_E}\quad(p\in E),
$$
with the minus for the chosen point and the plus for the
other. Use **any** distinct radii $a_p\in(0,1)$.

Fix any undirected tree on the matching events. For each
edge and each possible direction $E\to F$ designate a
point $p\in F$ in advance. Take arbitrary continuous
$T_1,\ldots,T_k$ on the torus. Then there is an orientation
of this tree, a choice of times and nonnegative real
weights solving
$$
              \sum_{E\to F}\lambda_{EF} c_p(a_p z_E)^j
                    =T_j,\qquad 1\le j\le k.                     \tag{1}
$$
One may insert [phases of winding zero](Tree-Matching-Degree.md#the-circle-phases-have-zero-winding)
as in the signed degree theorem. For piecewise smooth data
and almost every small constant perturbation of the target,
the weights can be taken strictly positive and all times
distinct modulo one.

In particular neither the choice of a matching, the shape
of the tree on it, nor the labels of its possible directed
edges have to be deferred until after seeing the target.
This substantially limits the information in mere existence
for the signed moment equations.

## An odd degree

Use **one real coordinate per edge**. Its sign chooses the
direction, with either fixed convention, and its absolute
value is the weight. At zero the term vanishes regardless of
direction, so the left side of (1) is a continuous map on
the product of the $k$-torus with $\mathbb R^k$.

We record a slightly general calculation. For $d$ variables
on a $d$-torus, take $d$ real coordinates, each choosing
between two nonzero columns
$$
                       b_i (w_i^j)_{j=1}^d
$$
on its two rays, multiplied by the coordinate magnitude.
The coefficients $b_i$ and nodes $w_i$ are continuous
nonzero complex functions on the torus with constant
$|w_i|$. Assume that when two nodes agree, their coefficient
phases agree. This makes the sum map proper. Indeed any
bounded image of unbounded weights, on normalizing by the
weight sum, would give a nonnegative vanishing combination
with total weight one. At coincident nodes the coefficients
cannot cancel, and the distinct columns are independent by
Vandermonde.

Split the node radii slightly to make them distinct, preserving
strict inequalities. This is a proper homotopy for the same
reason. Bounded targets can be subtracted and homotoped
away. For each choice of rays put the selected nodes in order
of decreasing radius, writing $i=1,\ldots,d$ for their ranks.
For a nonvanishing complex function $g$ write $[g]$ for the
row of its winding numbers on the torus. Form the rows
$$
             [b_i]+(d-i+1)[w_i]+\sum_{q<i}[w_q].                 \tag{2}
$$
Take the determinant in **fixed edge order**, regardless of
node rank. Up to one overall sign the degree is the sum of
these determinants over the ray choices, with a minus for
each choice of a negative coordinate. Indeed use the
[phase winding calculation](Tree-Radius-Orders.md#the-phase-winding)
at target $(0,\ldots,0,1)$. No solution lies at zero weight
since the inverse Vandermonde coordinates are all nonzero.
A small generic perturbation there has the same property.
Each negative coordinate reverses the orientation when
replaced by its magnitude. This proves (2) for the degree
count. It also works for continuous coefficients by uniform
approximation after splitting the radii.

Apply this with $d=k$, $b_i=c_p$, $w_i=a_p z_E$.
Each node winding is even. Modulo two the coefficient winding
is the unit row of the head pair $F$, or zero for head pair
zero. Thus the determinant is odd **exactly** when each
nonzero pair is a head once and pair zero is never a head.
There is just one such orientation, away from zero. The
total degree is odd. This gives a preimage for every target.
Images of weight-zero faces and time collisions are null
for piecewise smooth data, proving the generic assertion.

## Two prescribed stars and the other pairs

There is an analogous existence theorem on one fixed forest
at a [reversed pair of radii](Tree-Two-Radii.md#the-second-type-of-limit).
This time it retains actual visits between the short jumps.

Fix $s\ge1$, $d=2s+1$ and $m\ge 2s+2$. Put two disjoint
stars of degree $d$ at $p,q$ and an arbitrary matching on
the other points. There are $r=m-2s-2$ ordinary matching
edges. We have $D=r+1=k-2s$. Use the two radii and constants
of (3) and (4) of the [two-circle proof](Tree-Two-Radii.md#two-circles-and-a-monomial).

Take the torus of the following structured times. Set
$\xi=1$ and $\eta=e^{i d\theta}$, with $\theta$ modulo
$2\pi$. Use the jumps of
$$
    z f_p(z^2),\quad z f_q(z^2),\qquad
    f_p(w)=\frac{r_p+\eta w^s}{1+r_p\eta w^s},\quad
    f_q(w)=-\frac{r_q+\eta w^s}{1+r_q\eta w^s},\qquad
    z=e^{\pi i t},
$$
where the signs at $p,q$ are the signs of the real parts.
These are indeed the corresponding Blaschke products. The
inverse Cayley formula in the [step sign proof](Tree-Blaschke.md#odd-blaschke-products-for-step-signs)
gives an analytic lift vanishing at zero with bounded real
part and the stated boundary signs. The Poisson formula
recovers that lift.

In each star assign its leaves to the $d$ jumps modulo one
in any order at $\theta=0$, and follow those assignments
continuously. A leaf jumps oppositely to its center. For
each ordinary edge take one entrance time modulo two as
before. Every resulting visit has size $m$, since the
exchanges preserve size and all memberships reverse after
time one.

The leaf assignments are periodic as claimed. For one
center take the increasing lift of the argument of its
boundary function. Increasing $\theta$ by $2\pi$ at fixed
$t$ adds $2\pi d$, by the degree-one fractional factor.
Increasing $t$ by two also adds $2\pi d$. A jump tracked
at constant argument therefore moves back by exactly two
in $t$ as $\theta$ goes round. Thus we have a $D$-torus,
with every star event phase $z_E$ of winding $2$ on the
$\theta$-circle and every star leaf constant $c_i$ of
winding $1$ there. Each leaf has just one jump so $f_i=c_i$.

### The columns and the choices

Project the equations (7) of the
[two-radius calculation](Tree-Two-Radii.md#perturbing-the-zero-equations)
by multiplying the series by $(1+R_s\eta w^s)^2$ and
keeping orders $2s+1,\ldots,k$. For a source event $E$ and
a point $i$ in another component, write $u=a_i z_E$. The
column at a leaf or ordinary point $i$ is exactly
$$
                       c_i (u^s+R_s\eta)^2 (u^j)_{j=1}^D .       \tag{3}
$$
Indeed the removed space has numerator degree at most $2s$,
and the column follows by multiplying the geometric series.
In particular (3) does not involve the constant coefficients
of the exceptional products.

Fix any tree on the components **containing the edge between
the two stars**. For this edge take a fixed source event
in the $p$ star and two possible targets, distinct leaves of
the $q$ star. Give one of these leaves a low radius below
$R_s^{1/s}$, and the other a high radius above $a_q$.

For each other edge preassign one source event in its tail
and one target leaf or ordinary point in its head, for both
possible directions. Avoid the two designated leaves as
targets. Give every other possible target radius greater
than the two designated radii. Use distinct point radii
throughout. These requirements are consistent since the
stars have at least three leaves. They fit the two-radius
calculation by taking the low radius sufficiently small.

**For any continuous target on this torus with values in
$\mathbb C^D$, some times and nonnegative weights give it as
the sum of the chosen columns (3)**. Here one chooses a
direction on every edge except the star edge and one of the
two target leaves there. As before, for generic perturbations
of piecewise smooth data the weights are positive and all
exchange times distinct. Thus one can test colors of the
actual intermediate visits in the two-star order, with one
specified component tree.

### A degree equal to twice an odd integer

Use the two-ray calculation again. The coefficient in (3)
is nonzero. Coincident nodes have the same target point,
so their coefficients agree. Split the radii as before.
The two choices on the star edge have smaller radii than
all others, so that edge always gives the last row in
rank order.

For the high choice on this edge the winding of
$(u^s+R_s\eta)^2$ is $4s$ on the $\theta$-circle and zero
on the others. For the low choice it is $2d$ on that circle
and zero on the others. This follows by shrinking the smaller
of the two terms to zero in each case. The leaf windings and
the node windings agree for the two choices. Consequently
the difference of the two rows in (2) is twice the unit row
at $\theta$, up to sign. No other row changes.

Sum first over this choice, cancel the factor two and
delete its row and the $\theta$ column. Modulo two the
remaining rows are just the unit rows of the ordinary
heads, or zero for heads at either star. The component tree
with the star edge removed consists of two rooted trees.
Exactly one orientation gives odd determinant, directing
edges away from both roots. The degree is twice an odd
integer, also for $D=1$ using the empty determinant. This
proves the assertion. For the generic claim the coincidences
of a jump of $p$ with one of $q$ occur only at the exceptional
ticks of the [ordered interval calculation](Tree-Two-Radii.md#the-order-of-the-short-intervals).
Other collisions involve ordinary free times. These are all
lower dimensional as required.

## Lifting the prescribed two stars to exact zeros

For the compatible tests in (1) of the
[two-radius theorem](Tree-Two-Radii.md#the-second-type-of-limit),
these prescribed disjoint stars actually occur as limits of
zeros at positive $\varepsilon$. More precisely, for almost
every perturbation $v$, for all sufficiently small
$\varepsilon>0$ there is a zero approaching a timed forest
in the specified torus. Its hidden arrows use one of the
choices above.

### The transverse derivative at the exceptional products

At the two exceptional products the derivative
$$
      (\dot f_p,\dot f_q)\ \longmapsto\
            [b\dot f_p(a w)+B\dot f_q(A w)]
$$
onto the space $W_{P_0}$ of the [projection calculation](Tree-Two-Radii.md#perturbing-the-zero-equations)
has full real rank $4s$. Here $a,A,b,B$ are the exceptional
radii and weights in their order there. In taking the
derivative vary the $2s+1$ jump times of each point freely.
These are local coordinates for degree $s$ Blaschke products.
Indeed by (3) of the [step sign proof](Tree-Blaschke.md#odd-blaschke-products-for-step-signs)
the map from jumps to products is smooth. Conversely the
jumps are recovered by the simple crossings of the imaginary
axis by the odd boundary function, as above. Products near
the indicated ones have smooth coordinates given by their
simple interior zeros and a phase.

The image lies in $W_{P_0}$ by differentiating the rational
functions. A kernel element satisfies, as a rational identity,
$$
                 b\dot f_p(\rho z)+B\dot f_q(z)=C,\qquad
                           \rho=a/A ,                            \tag{4}
$$
for a complex constant $C$. Indeed the denominator is the
common squared denominator after scaling, and the numerator
has degree at most $2s\le k$.

Postcompose $f_p$ by a fixed disk automorphism sending
the unvaried product to $H(z)=z^s$. Then
$\dot H(z)=\sum_{j=0}^{2s}u_j z^j$ by differentiating
a Blaschke product at the monomial. Explicitly its numerator
polynomial has degree $s$ and the denominator is constant at
the monomial, so the derivative has degree at most $2s$.
On $|z|=1$ we have $\operatorname{Re}(\dot H/z^s)=0$.
On $|z|=\rho$ this real part has only frequencies $0,\pm s$.
Indeed by (4) the circle traced by $f_p(\rho z)$ for
$|z|=1$ is, to first order, merely translated by $C/b$,
with a tangential reparametrization coming from $\dot f_q$.
A fixed Möbius map sends these translated circles to circles.
Differentiating the equation of a varying circle at the
centered circle traced by $\rho^s z^s$ proves the frequency
claim.

Consequently for $1\le j<s$,
$$
       u_{s+j}+\overline{u_{s-j}}=0,\qquad
       \rho^j u_{s+j}+\rho^{-j}\overline{u_{s-j}}=0 .
$$
These coefficients vanish. The remaining variation
$u_0+i y z^s-\bar u_0 z^{2s}$, $y$ real, is exactly tangent
to disk automorphisms of the monomial, by differentiating
the automorphisms at the identity. The same holds for
$\dot f_p$ at the original product. Among these variations,
the radius of the circle $f_p(\rho S^1)$ must be stationary
by (4). Its value
$$
                 \frac{\rho^s(1-r_p^2)}
                              {1-\rho^{2s}r_p^2}
$$
has strictly negative derivative with respect to $r_p>0$.
Hence at most the two phase directions remain. Once $\dot f_p$
is fixed, (4) determines $\dot f_q$ uniquely, since a constant
variation tangent at every point of a circle is zero. The
kernel dimension is exactly two, realized by the phases
$\xi,\eta$ in the two-radius formula. This proves the rank
assertion.

### Restoring the short visits

Use the torus above to set $\xi=1$, removing time translation.
Apply the two-ray calculation to the projected target obtained
from $(T_j+v_j(i f_1(0))^{2j+1})_j$ by multiplying by
$P_0=(1+R_s\eta w^s)^2$ and keeping orders $2s+1$ through $k$.
At every fixed torus point the perturbations $v$ map onto
$\mathbb C^D$, since point one is ordinary and the projection
is surjective. For almost every $v$ all solutions are regular
with distinct times and positive weights. Indeed on each
smooth piece the equations including $v$ are a submersion,
so apply Sard's theorem to the projection of their zero set
onto $v$. All lower-dimensional seams are excluded by the
same argument.

At such a solution expand every event $E$ through the
internal points chosen on arrows with source $E$, in any
fixed order. This gives a tree on the original points.
Indeed each component of the visible forest stays connected
and the arrows join those components as a tree. The total
edge count is $2m-1$. The small times are given by (4)
and (5) of the [time lifting argument](Tree-Moment-Degree.md#lifting-a-solution),
with $F$ there the event at which the internal point has
its one main jump. Every internal point is ordinary by
construction. We may choose the time of any one exchange
in the group to specify the group time. For events of a star
use the exchange touching the center. Thus every jump time
of $p,q$ can be taken as an actual coordinate. The excluded
seams may include ties of the scaled short times, again
proper linear conditions on the weights at fixed distinct
torus times.

In addition to the torus parameters and the scaled weights
take $4s$ real coordinates transverse to the two phases
in the jumps of $p,q$, with origin on the unperturbed
family. Multiply those transverse coordinates by
$\varepsilon$ in constructing the timed path. Divide the
equations (1) of the two-radius theorem by $\varepsilon$.
They now extend smoothly to $\varepsilon=0$ on the chosen
order of visits. The transverse variables supply a linear
isomorphism to $W_{P_0}$ by the derivative just proved.
The other terms are the target minus the columns before
projection, by the ordinary-point first variation in the
[time lifting argument](Tree-Moment-Degree.md#lifting-a-solution).
Thus the projected equations hold, and the transverse
variables are uniquely determined by the remaining equations.
The differential is invertible by the regularity of the
projected solution and the transverse isomorphism. Here the
projection may depend on the torus variables, since the
full residual vanishes at the solution. The inverse function
theorem gives the asserted exact zeros.
