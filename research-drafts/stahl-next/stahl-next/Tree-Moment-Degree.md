# A signed degree on timed geodesics

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Projection by Blaschke products](Tree-Blaschke.md#a-moment-theorem-on-actual-geodesics) ·
[Connection integral](Tree-Frequencies.md#a-common-zero-on-the-time-simplices) ·
[Tree orientations](Tree-Path-Counts.md#the-signed-weight-of-a-tree)

## The degree

Use the data of the [moment theorem](Tree-Blaschke.md#a-moment-theorem-on-actual-geodesics)
with $n=2m$, $k=m-1$, $l=2k+1$. Allow also smooth compatible
unit complex functions $\beta_p,\gamma_p$, invariant under
time translation. They may all be taken equal to one.

Take all timed geodesics normalized to have point one entering
at time zero. Index the matching edges in chronological order
$E_1,\ldots,E_m$, writing $t_1=0<t_2<\cdots<t_m<1$ for their times.
On these $m$ edges as vertices take every oriented tree, allowing
arbitrary orientations. On each arrow $E\to F$ choose one point
$p\in F$. With one positive real coordinate $\lambda_{E F}$ per
arrow, form the map to $\mathbb C^k$ given by
$$
  \Phi_j=\sum_{E\to F}\lambda_{E F}\,\beta_p c_p
                (\gamma_p a_p z_E)^j-T_j,\qquad 1\le j\le k.     \tag{1}
$$
Here $c_p,z_E$ are the phases of the moment theorem and
$a_p$ are the fixed distinct radii.

Choose any ordering of the arrows. Let $D$ be the matrix with
columns $\mathbf e_F-\mathbf e_E$ in that order, omitting the
row of $E_1$. Use domain coordinates $t_2,\ldots,t_m$ and
then the $\lambda$ coordinates in arrow order. Write $o_E$
for the outdegree at $E$, and $s_p$ for the number of arrows
labeled by $p$.

For almost every $v\in\mathbb C^k$ the preimages of $v$ over
these maps are finite, regular and satisfy
$$
 \boxed{\displaystyle
   \left|\sum_{\Phi=v} \det D\ \operatorname{sgn}\det d\Phi\,
            \prod_E o_E!\,\prod_p(2s_p-1)!!\right|
                  =(2k+1)!\,(2k-1)!! .}                         \tag{2}
$$
We use $(-1)!!=1$. Each $\det D$ is $1$ or $-1$ by the tree
condition. Reordering arrows changes both signs together.

The identity counts solutions on geodesics only. The exchange
trees on $2m$ points have been removed. What remains is a
sum over trees on the $m$ events. In particular no assumption
that the arrows all point to one root is made.

## The signed count before taking the limit

For $k$ smooth compatible complex functions $U_j$ of nonzero
frequencies $w_j$ in the convention $e^{i w_j u}$, suppose
all common zeros are interior and regular in the sections
$t_0=0$ of the full tree simplices. With the ordinary ordered
time coordinates on each section we have
$$
 \left|\sum_P\mu(P)\sum_{U=0}\operatorname{sgn}\det dU\right|
              =\frac{k!}{(2k)!}\prod_j\frac{|w_j|}{2\pi}.         \tag{3}
$$
Here $\mu$ is the normalized signed measure on ordered tree
paths $P$.

Indeed away from the zeros take $u=U/\|U\|$ and use the
connection $\eta=\sum_j\operatorname{Im}(\bar u_j\,du_j)/w_j$
from the [common zero theorem](Tree-Frequencies.md#a-common-zero-on-the-time-simplices).
Its top curvature power vanishes. Compare with the canonical
connection $\alpha$ by the same transgression, excising small
balls around the zeros. The original simplicial boundary
terms cancel by compatibility. On each shrinking boundary
the smooth connection and its curvature pull back to zero
in the limit, leaving up to one global sign
$\eta(d\eta)^{k-1}$. Its integral is the local degree times
$(2\pi)^k/\prod_j w_j$. For the latter factor use Stokes
on the unit ball in $\mathbb C^k$ with
$\sum_j(x_j\,dy_j-y_j\,dx_j)/w_j$. Comparing with the absolute
canonical integral $k!/(2k)!$ gives (3).

Use for $U_j$ the left side of (5) of the
[Blaschke proof](Tree-Blaschke.md#forcing-one-jump-at-every-point),
with the modification
$$
                  F(w)=\sum_p b_p\beta_p f_p(\gamma_p a_p w).
$$
The constant-function argument is unchanged by these phases.
The distinct radii still make the columns independent when
the zeros are grouped at limiting times. Hence for almost
every $v$ all limits of common zeros as $\varepsilon\downarrow0$
are on the geodesics and arrow data of (1). Here the extra
unit factors merely multiply each column or rotate its node.

## Regularity and compactness

By Sard's theorem, outside a further null set all preimages
in (1) are regular. For fixed $v$ the weights are bounded
on all these preimages. Otherwise divide by their sum and
take limits, passing to fixed discrete data. Group the columns
by point and limiting time. Within each group the limiting
coefficient is a nonzero phase times the sum of the normalized
weights, with at least one sum positive. Independence of
the grouped columns again gives a contradiction.

No preimages can escape through a collision of times or
vanishing of a weight, outside a null set of $v$. Indeed the
remaining boundary data have at most $2k-1$ parameters, and
(1) extends smoothly from each simplex. Thus the preimages
are finite. We also exclude any codimension-one coincidences
of the small times described below, by the same dimension
argument applied to (1).

## Lifting a solution

Fix a preimage of $v$ under (1). For every event $E$ write
$u\to v'$ for the direct exchange from its departing to its
arriving point. Insert the point labels of its outgoing arrows,
in any order, as internal vertices of a simple path
$$
                    u=p_0,p_1,\ldots,p_d,p_{d+1}=v',
                    \qquad d=o_E .
$$
They are distinct by the tree on events. These paths together
form a tree on points. They are connected by the event tree
and have $m+k=2m-1$ edges in all.

Direct each exchange from $p_i$ to $p_{i+1}$ and write $x_i$
for its time in the group at $E$. For $p=p_i$ internal put
$\xi_i=-\phi_p(t_E^-)$ on the geodesic and prescribe
$$
        x_0=t_E,\qquad x_i-x_{i-1}=\xi_i\delta_{E F},\qquad
        \delta_{E F}>0,                                        \tag{4}
$$
where $p\in F$. If $p$ is absent at the start of the group
it must receive before departing. When present it must depart
before receiving. Thus (4) is exactly the local feasibility
condition. Every lift has these directions since the internal
points must balance. The coordinate $t_E$ in (4) may vary
near its limiting value, with $t_1=0$ fixing translation.

The needed first variation is
$$
 \lambda_{E F}
      =2\pi b_p |\sin\pi(t_E-t_F)|\,
                \delta_{E F}/\varepsilon                         \tag{5}
$$
in the limit. More explicitly, use (5) as the change of
coordinates before taking the limit. Then $U/\varepsilon$
extends smoothly in these coordinates to
$v-\Phi$ at $\varepsilon=0$.

To see the derivative, the sign of $p$ has a single main
jump and one short reversal of duration $\delta_{E F}$
near each $t_E$ at which it is internal. Moving the main jump
alone gives zero derivative of every positive coefficient
of $f_p$. At a short reversal near $t_E$ the change of
the sign is $-2\phi_p(t_E)$ on that interval and the opposite
at its translate by one. Differentiate (3) of the
[step sign calculation](Tree-Blaschke.md#odd-blaschke-products-for-step-signs)
at the single-jump sign with phase $c_p$. For $j\ge1$ the
derivative of $[w^j]f_p$ with respect to this duration is
$$
 \begin{aligned}
  -\pi\phi_p(t_E)e^{-\pi i t_E}
        (1+c_p^2 e^{2\pi i t_E})z_E^j
    &=-2\pi |\sin\pi(t_E-t_F)|\, c_p z_E^j .
 \end{aligned}
$$
Only the duration matters to first order. The derivatives
of the extra phases multiply vanishing positive coefficients.
These formulas prove (5) and the asserted smooth limit in
each fixed order of the small times.

For completeness, a sequence of actual common zeros tending
to a geodesic must have all $\delta_{E F}=O(\varepsilon)$.
Otherwise divide the displayed first variations by the largest
duration, using the smooth expansion around the geodesic with
the same $t_E$. Independence of the $k$ columns of (1) gives
a contradiction. The scaled limiting weights must be positive
by the boundary exclusion. Moreover two of the $x_i$ within
a group are equal exactly when a nonempty consecutive sum
of the signed durations in (4) vanishes. In (5) this is a
proper linear condition on the positive $\lambda$ at fixed
distinct $t_E$, so it is among the excluded coincidences.

Consequently the chronological order of every group is
strict at the scaled limit. For each choice of the internal
orders, the inverse function theorem gives one and only one
nearby zero for all sufficiently small $\varepsilon>0$,
and it is regular. Compactness and the limiting argument
exclude all other zeros. The number of choices of internal
orders is $\prod_E o_E!$.

## The two orientations

We verify that, up to a single global sign, the contribution
of each lift is
$$
          \operatorname{sgn}\mu(P)\operatorname{sgn}\det dU
                    =\det D\,\operatorname{sgn}\det d\Phi .       \tag{6}
$$
The comparison with $v-\Phi$ introduces no sign in real
dimension $2k$. The rest of the Jacobian sign is that of
the change from $t_E,\delta_{E F}$ to chronological times.
Include the translation coordinate first on both sides,
so all $m$ event times may be used before the durations.
Using $x_0$ in the first event rather than the earliest
time to fix translation does not affect orientation, since
the translation vector increases both at unit speed. Cyclic
rotation of an odd number of times is even, and changing the
representative by translation acts on each equation by a
complex rotation at a zero.

For an event, first keep its exchange times in order from
$u$ to $v'$ along the simple path. The wedge of these time
differentials becomes by (4)
$$
                   dt_E\wedge\bigwedge_{i=1}^d
                                \xi_i\,d\delta_{E F_i},
$$
where $p_i\in F_i$. Chronological sorting introduces its
permutation sign.

Now use the [tree wedge and exchange signs](Tree-Path-Counts.md#the-signed-weight-of-a-tree)
for $\mu$. Up to positive factors, an exchange from $a$ to
$b$ carries the difference $y_b-y_a$ with $y_i=dx_i/x_i$
in the sphere calculation, and the operator
$-e_b\wedge\iota_{e_a}$ on exterior vectors. Here the $x_i$
are sphere coordinates only, evaluated at a point with all
coordinates positive. Reversing the entire wedge to match
matrix multiplication gives just a global sign. Sort the
differences within an event back into simple path order.
The sign exactly cancels the chronological sorting sign
of the time coordinates.

The operator product at this event, applied in chronological
order to the actual starting wedge, equals the direct exchange
operator times $\prod_i(-\xi_i)$. Indeed for a single internal
point, composition through an initially absent point gives
minus the direct operator, while through a present point it
gives plus the direct operator. This follows by anticommuting
exterior multiplication and contraction. For a longer chain,
the required comparisons among the operations are just
those between neighbors in the simple path, ordered at their
common point by (4). Any two linear extensions are related by
commuting disjoint operations. A chosen adjacent pair along
the simple path can be placed consecutively since contracting
that comparison leaves an oriented path. Compose the pair
and induct. The factors $\xi_i$ therefore cancel against the
time-coordinate factors, leaving the common sign $(-1)^k$.

In the remaining wedge of sphere differences replace
successive differences along each simple path by differences
from its initial point $u$. This gives one factor $y_{v'}-y_u$
for the event and one factor $y_{p_i}-y_u$ per outgoing arrow.
Move the event factors to the front in chronological event
order, and put the others in the chosen arrow order.
The same operation on time coordinates has identical sign
apart from moving the direct factor from last to first
within each event. Those latter moves have total sign $(-1)^k$.

Modulo the direct differences, the two $y$ coordinates of
each event agree. The remaining factors are therefore just
the incidence differences of the arrows. In the ordered
basis of event differences from $E_1$ their determinant
is $\det D$. Finally, the direct exchanges with the Hodge
star, the direct differences and this basis of event differences
give a common sign for every oriented ordered matching. Indeed
relabeling points relates any two such matchings and its
determinant sign occurs both on the Hodge star and on the
volume orientation. This proves (6).

## Normalization

Each lift has $2l$ cuts and complementary choices in the
ordered paths of (3). They give the same orientation. These
are exactly the choices forgotten by the normalization at
point one, using cyclic rotation with complementary continuation.
Its [absolute mass](Tree-Point-Forms.md#agreement-of-the-two-signs)
per ordered path is
$$
                \frac{\prod_p(2s_p-1)!!}
                       {4^k\,2l!\,(2k-1)!!}.
$$
With frequencies $w_j=-\pi(2j+1)$ the right side of (3) is
$(2k+1)/4^k$. Combining (3), (6), the lift count and this
mass gives (2).
