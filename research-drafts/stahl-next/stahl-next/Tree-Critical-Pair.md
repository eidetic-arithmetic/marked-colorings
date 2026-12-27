# The critical double star and its two geodesic rows

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Reversed radii](Tree-Two-Radii.md#two-circles-and-a-monomial) ·
[Two common points](Two-Spare-Paths.md#necessary-configurations-at-a-first-failure) ·
[The geodesic problem](Cut-Paths.md#relation-to-instability-in-consensus)

## A local equation for the geodesic question at odd rank

Put $m=2s+1\ge3$. Choose two points $p,q$ and an ordered
geodesic $U_0,\ldots,U_{2s}=\bar U_0$ on the other $4s$
points, using steps $x_j\to y_j$. The bar here complements
inside those $4s$ points. Two lists of $m$-sets are
$$
 \begin{aligned}
     A_j&=\{p,q\}\cup(U_{j-1}-x_j),\\
     B_j&=U_{j-1}+y_j,\qquad 1\le j\le 2s .
 \end{aligned}                                                    \tag{1}
$$
Each list is a Johnson geodesic of length $m-2$. Indeed the
consecutive steps are $x_{j+1}\to y_j$ in the first list and
$x_j\to y_{j+1}$ in the second. In particular $p,q$ are common to the
first list and absent throughout the second.

At the equality $b a^s=B A^s$ excluded in the
[two-radius calculation](Tree-Two-Radii.md#two-circles-and-a-monomial),
there is a singular solution of the moment equations at
which all visits in (1) have duration zero. Its local
equation has one real null direction with a nonzero
quadratic term. Opening the solution in one direction
retains **all of the first list** as short visits, and
opening it the other way retains **all of the second**.
No mixture of their entries is needed.

We give a single compatible perturbation that detects whether
one of the two actual rows is monochromatic. Thus at odd rank
the full problem is equivalent to the existence of a nontrivial
local branch for that perturbation somewhere among these
singular solutions. This does not follow from the global
degree. The two sides of the quadratic singularity carry
opposite local orientation signs.

## The collapsed solution

Use a double star with the central exchange $pq$ at time
zero. Let $p$ enter and $q$ depart. At time
$t_j=j/m$, $1\le j\le 2s$, make two simultaneous exchanges.
One center takes $x_j$ out of the set and the other puts
$y_j$ in. Use the absent center for the first action and
the present center for the second. This is shorthand for
exchanging the indicated leaves with their centers. Between
these times the visits have exactly one center present. The
leaf sets are $U_j$ in order. The two simultaneous steps
are disjoint, so both orders are valid. The tree and its
ordered sublists at each center are now fixed.

Hold the central time at zero. Write $P_j,Q_j$ for the
separate times at $p,q$ near $t_j$. They are free local
coordinates across the adjacent orders. If the center
initially absent is used first the intermediate set is $A_j$,
and if the present one is used first it is $B_j$.

Use the [point products](Tree-Blaschke.md#odd-blaschke-products-for-step-signs)
$f_p,f_q$ and take $0<a<A<1$, $b>B>0$ with
$b a^s=B A^s=C$. Put $\rho=(a/A)^s=B/b$. The $2s$ complex
equations are the positive coefficients of orders $1$ through
$2s$ of
$$
                    F(w)=b f_p(a w)+B f_q(A w).
$$
All other points have constant products here. The unperturbed
solution at $P_j=Q_j=t_j$ has
$f_p(w)=-i w^s$ and $f_q(w)=i w^s$, by the boundary signs
of the odd products at the regular jumps.

## The quadratic term and all the short intervals

At the collapsed solution the derivative of the coefficient
map has rank $4s-1$ over the reals. Its image is the kernel
of the imaginary part at order $s$. A real kernel parameter
$u$ gives the variations
$$
          \dot f_p=i(1-w^{2s}),\qquad
          \dot f_q=-i\rho(1-w^{2s}).
$$
Indeed a tangent to either product at its monomial has degree
at most $2s$ by differentiating numerator and denominator.
On the circle the variation divided by the original monomial
is purely imaginary, or equivalently its
coefficients $v_j$ satisfy
$v_{2s-j}=\bar v_j$. The fixed jump at zero also gives
$\sum_j v_j=0$. These describe all tangents by dimension,
using the [jump coordinates](Tree-Fixed-Cones.md#the-transverse-derivative-at-the-exceptional-products).
For $1\le j<s$ the equations at $j$ and $2s-j$ force both
products' variations there to vanish since $a<A$. At $2s$
the two constant variations must be in ratio $-\rho$.
Using the fixed jump in the equation at $s$ forces their
real parts to vanish, as claimed.

To compute the missing coefficient take the curve
$$
 f_p(w)=-i\frac{w^s-u}{1-u w^s},\qquad
 f_q(w)= i\frac{w^s-\rho u}{1-\rho u w^s}.
$$
It fixes the central jumps and has the indicated tangent.
Exactly on this curve
$$
                   \operatorname{Im}[w^s]F=C(1-\rho^2)u^2 .      \tag{2}
$$
Since the missing functional kills the entire derivative,
this quadratic coefficient is the same for any smooth
curve with that tangent.

The corresponding first-order times are
$$
 \begin{aligned}
 P_j&=t_j+(-1)^j d_j u+O(u^2),\\
 Q_j&=t_j+(-1)^j \rho d_j u+O(u^2),\qquad
 d_j=\frac{2\sin(\pi j/m)}{\pi m}>0.                             \tag{3}
 \end{aligned}
$$
For $p$ differentiate the vanishing of
$\operatorname{Re}(e^{\pi i t} f_p(e^{2\pi i t}))$. At $t_j$
its time derivative is $(-1)^j\pi m$ and its variation from
the kernel is $-2\sin(\pi j/m)$. For $q$ the time derivative
negates and the latter variation is multiplied by $-\rho$.
Thus for $u>0$ the center initially present moves first at
**every** pair, while for $u<0$ the other moves first.
The short visits have lengths $(1-\rho)d_j |u|+O(u^2)$.

## A test that detects a monochromatic row

Let $h$ be any antipodal signing. On every timed path put
$$
 L=\int_0^1 [\phi_p(t)=\phi_q(t)]\,dt,\qquad
 N=\int_0^1 [\phi_p(t)=\phi_q(t)]\,\phi_p(t) h(t)\,dt.
$$
The integrands have period one. These functions are linear
in durations, invariant under translation and compatible
with deleting zero visits. Put
$$
 \delta=\frac{\min_j d_j}{\sum_j d_j},\quad
 W=(1-\rho)\sum_j d_j,\quad
 H=N^2-(1-\delta)^2 L^2 .
$$
Choose once and for all
$$
          K>\frac{C(1-\rho^2)}
                    {(1-(1-\delta)^2) W^2}.
$$
For $\epsilon>0$ use all the previous equations except
at order $s$, where the equation becomes
$$
            [w^s]F+(K H-\epsilon^2)[w^s]f_p=0.                   \tag{4}
$$
The added term is compatible, with the same frequency as
the original equation. It is defined even on paths having
no equal-center visits.

For all sufficiently small $\epsilon>0$, the zeros near
the indicated collapsed solution consist of one branch
with $u<0$ if and only if the row $A$ is monochromatic, and
one branch with $u>0$ if and only if $B$ is monochromatic.
There are no other nearby zeros.

To prove this choose linear local coordinates $(u,x)$ on
the jump times, with the $u$-axis the kernel direction
in (3) and $x$ transverse. On each order of the jumps the
equations extend smoothly across the collapsed point by
keeping that order in the duration formulas. First solve
all equations except the missing imaginary part at $s$.
By the rank computation these determine $x$ uniquely and
smoothly in $u,\epsilon^2$ near zero on each extension.
At $u=0$ we have $x=0$ for all small $\epsilon$, since
the added term there is purely imaginary. The derivative
of $x$ in $u$ at $(0,0)$ is zero since $H$ has no linear
term. Thus
$$
                  x=O(u^2+|u|\epsilon^2).
$$
There are finitely many orders. By (3) the only actual
solutions with $u\ne0$ therefore have the indicated rows.
At $u=0$ the missing equation is violated for $\epsilon>0$.

On the side with row signs $h_j$ we have
$$
  H= W^2 u^2
      \left(\left(\frac{\sum_j d_j h_j}{\sum_j d_j}\right)^2
                         -(1-\delta)^2\right)
                          +O(|u|^3+u^2\epsilon^2).
$$
Indeed all short visits on this side have the same membership
sign of $p$, and all other visits have centers in opposite
states. The weighted mean has modulus one for a monochromatic
row. Otherwise its modulus is at most $1-2\delta$.

The remaining scalar equation now has the form
$$
                    \epsilon^2+J u^2+o(\epsilon^2+u^2)=0
$$
by (2) and (4). The coefficient $J$ is $C(1-\rho^2)$
minus $K$ times the indicated leading coefficient of $H$.
It is negative exactly for a monochromatic row and positive
otherwise. In the negative case any nearby solution must
have $|u|/\epsilon\to 1/\sqrt{-J}$ as $\epsilon\downarrow0$.
Set $u=\epsilon y$ and divide the smooth extension by
$\epsilon^2$. The resulting equation extends smoothly to
$1+J y^2=0$, giving one branch on the specified side by
the inverse function theorem. The positive case gives none.

## The global question in this local form

Allow every choice of $p,q$ and of the ordered residual
geodesic. A local branch in this test gives a monochromatic
geodesic of length $m-2$ and hence a
[one-change geodesic](Cut-Paths.md#relation-to-instability-in-consensus).
Conversely every monochromatic geodesic of length $m-2$
occurs as a first row in (1). Take its two common points as
$p,q$. In order, the exchanges on its other points prescribe
$x_2,\ldots,x_{2s}$ and $y_1,\ldots,y_{2s-1}$. Use the two
unused points for $x_1,y_{2s}$, in either order. This makes
the required geodesic on $4s$ points.

Thus the local problem with (4) is equivalent to the original
one at odd rank. Nonvanishing of the
[global frequency count](Tree-Frequencies.md#a-common-zero-on-the-time-simplices)
alone does not give such a local branch. For instance both
point products are constant on trees where $p,q$ are leaves,
and the equations then vanish there irrespective of $h$.
