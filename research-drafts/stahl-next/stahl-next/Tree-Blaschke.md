# A holomorphic projection from tree times to geodesic times

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The common zero theorem](Tree-Frequencies.md#a-common-zero-on-the-time-simplices) ·
[The uniform signed projection](Tree-Retractions.md#a-uniform-projection-to-geodesics) ·
[Alternation at a point](Tree-Star-Visits.md#the-law-on-actual-sets)

## A moment theorem on actual geodesics

Put $n=2m$, $k=m-1\ge1$, $l=2k+1$. Use the
[time simplices](Tree-Frequencies.md#a-common-zero-on-the-time-simplices)
of paths of $l$ exchanges forming a spanning tree. Continue the
visits by complementation after time one. A path with zero
durations retains just the positive-duration visits. In
particular, successive exchanges at the same time act together.

For a middle set write $\phi_p$ for the membership sign of point
$p$, positive on presence. On the timed paths take any smooth
compatible complex functions $T_j$ for $1\le j\le k$, transforming
by $e^{-\pi i(2j+1)u}$ when all times are translated by $u$.
They can depend on an arbitrary antipodal coloring of the actual sets.
Fix real radii $1>a_1>\cdots>a_n>0$.

For almost every $v\in\mathbb C^k$, there is a timed **geodesic**
to a complement, with $m$ distinct exchange times $t_E$ modulo one,
one per matching edge $E$. Normalize by putting a jump of
$\phi_1$ from negative to positive at time zero. For a point $p$
in $E$, write
$$
             c_p=-i\,\frac{\Delta\phi_p(t_E)}2\, e^{-\pi i t_E},
             \qquad z_E=e^{-2\pi i t_E}.                         \tag{1}
$$
Use the complementary continuation in taking the jump, so these
values do not depend on the lifts of the times. We have
$c_p=-c_q$ within a matching edge $pq$ and $c_1=-i$.

There are a tree on the $m$ matching edges, an orientation of
each tree edge $E\to F$, a point $p\in F$ on each such arrow,
and positive real numbers $\lambda_{E F}$ such that
$$
 T_j+v_j
      =\sum_{E\to F}\lambda_{E F}\,c_p(a_p z_E)^j,
                    \qquad 1\le j\le k .                         \tag{2}
$$
Here $T_j$ is evaluated on the timed geodesic. It is a face of
a timed tree path. Indeed the $E$ exchange comes from a simple
path on the points, with endpoints the pair $E$ and internal
points the labels on the arrows leaving $E$.

Thus compatible tests on the full time simplices have a
simultaneous realization by only $k$ positive real weights
and the $k$ free exchange times on a true geodesic, after
an arbitrarily small generic perturbation. This gives a
different projection from signed averaging. The theorem does
not yet force a prescribed sign pattern on the geodesic.

## Odd Blaschke products for step signs

For any antipodal step sign $\phi(t)$ with period two and
$\phi(t+1)=-\phi(t)$, take the analytic function
$$
 G(z)=\frac12\int_0^2 \phi(t)\frac{e^{\pi i t}+z}{e^{\pi i t}-z}\,dt,
                 \qquad |z|<1.
$$
It is odd. The Poisson formula gives $|\operatorname{Re}G|<1$.
Each coefficient is a smooth compatible function of the timed
visits when the sign is read at the visits. In particular
the coefficient of $z^b$ for $b>0$ is
$\int_0^2\phi(t)e^{-\pi i b t}\,dt$.

If there are $d=2s+1$ jumps in a half-period, then
$$
                \tan(\pi G(z)/4)=z f(z^2)                       \tag{3}
$$
for a finite Blaschke product $f$ of degree $s$, including
unimodular constants for degree zero. Indeed, by integration by
parts on each constant interval and the power series for the
logarithm,
$$
 e^{\pi iG(z)/2}
       =\prod_{t}\left(1-ze^{-\pi i t}\right)^{-\Delta\phi(t)/2},
$$
where the product is over the $2d$ jumps modulo two. This
rational function has degree $d$, with no common factor in
the numerator and denominator. Its Cayley transform
$\tan(\pi G/4)$ has the same degree, takes the open disk into
itself and has modulus one on the circle. For the last assertion
use the boundary real part of $G$ away from the jumps, and
continuity of the rational transform at the jumps. Such a
function is a finite Blaschke product, as is seen by dividing
out the Blaschke factors at its zeros in the disk and applying
the maximum principle to the quotient and its inverse.
Oddness now gives (3) with $1+2\deg f=d$.

For a single jump per half-period, the constant $f$ is the
number $c$ of (1), by the linear coefficient in (3).
In general $[w^j] f(w)$ transforms by
$e^{-\pi i(2j+1)u}$ under time translation and remains smooth
and compatible through collisions. This follows directly by
expanding (3) at zero, with no choices of roots.

## Forcing one jump at every point

Let $f_p$ be (3) for $\phi_p$. On a tree path let $d_p$ be
the degree of point $p$. There are at most $d_p$ jumps at $p$.
Thus
$$
                   \sum_p\deg f_p
                    \ \le\ \sum_p(d_p-1)/2=k .                   \tag{4}
$$
Choose positive $b_p$ with $b_p>\sum_{q>p}b_q$ for each $p$.
Set $F(w)=\sum_p b_p f_p(a_p w)$.

For any $\varepsilon>0$ and $v\in\mathbb C^k$, apply the
common zero theorem to
$$
   [w^j]F(w)+\varepsilon
          \left(T_j+v_j\left(i f_1(0)\right)^{2j+1}\right),
               \qquad j=1,\ldots,k.                             \tag{5}
$$
All the required frequencies are nonzero and the two terms
have the same frequency in each equation. As
$\varepsilon\downarrow0$ take a subsequence on one tree path
with converging times, initially working modulo time translation.
The limiting function $F$ has its first $k$ positive coefficients
zero. By (4) it is rational with numerator and denominator of
degree at most $k$, hence constant.

In fact **every $f_p$ at the limit is constant**. Otherwise take
the first nonconstant one in radius order. Evaluate the
constant identity on $|w|=1/a_p$. All later terms have modulus
at most their weights. But $f_p(a_p w)$ takes both $1$ and
$-1$ on that circle, so the difference at those two arguments
cannot cancel by the strict weight inequality.

Consequently every point changes exactly once among the
surviving visits. Translate to the normalization at point one.
There are $r\le m$ distinct limiting exchange times modulo one.
Each such time uses at least two points. To see this, the
exchanges grouped there form a nonempty subforest, and each
leaf changes membership. The limiting step is the simultaneous
change at all odd-degree points of this subforest.

## The first order terms at the boundary

Before passing to the limit, take the degrees of the $f_p$
constant along the subsequence. Every zero $\alpha$ of $f_p$
tends to the unit circle since the limiting function is a
nonzero constant. Moreover each limit is
$e^{2\pi i t}$ at one of the $r$ limiting exchange times. Indeed
the product formula for $e^{\pi iG/2}$ converges
locally across every other boundary arc, since its potential
zeros and poles come from the original jumps. The Cayley
transform there converges to the single-jump transform,
which has no zeros on the arc. Here one uses both square
roots in (3), or equivalently the antipodal continuation of
the jump times.

Write $D=\sum_{p,\alpha}(1-|\alpha|^2)$ with zeros repeated
according to multiplicity. For $1\le j\le k$ the factored
Blaschke product gives
$$
 [w^j] f_p(w)
       =-c_p\sum_\alpha (1-|\alpha|^2)\bar\alpha^{\,j}
                     +o(D).                                    \tag{6}
$$
In fact divide a factor by its value at zero. Its positive
coefficient of order $j$ becomes
$-(1-|\alpha|^2)\bar\alpha^{j-1}/\alpha$, so all terms
using two such coefficients are $O(D^2)$. Replacing the
constant factor $f_p(0)$ by its limit and $1/\alpha$ by
$\bar\alpha$ incurs only $o(D)$. With no zeros the error
in (6) is taken as zero.

We have $D=O(\varepsilon)$. Otherwise divide (5) by $D$ and
take limits after extracting all ratios
$(1-|\alpha|^2)/D$. The nonnegative ratios sum to one.
Group together zeros of one point tending to one limiting time
$t$. This yields a nontrivial relation among columns
$$
                    \big((a_p e^{-2\pi i t})^j\big)_{j=1}^k .
$$
Distinct points have distinct radii and the nonempty groups
for each point have distinct times. The at most $k$ columns are
linearly independent by the Vandermonde determinant. Their
coefficients cannot all vanish since each grouped sum has a
single nonzero factor $b_p c_p$ multiplying nonnegative weights.
This proves the bound.

Divide (5) by $\varepsilon$ and pass to limits again.
The result is
$$
       T_j+v_j
          =\sum_{p,t} \lambda_{p,t}\,c_p
                        (a_p e^{-2\pi i t})^j,                 \tag{7}
$$
with at most $k$ positive weights, the nonzero limits of the
grouped sums of $b_p(1-|\alpha|^2)/\varepsilon$.

## Excluding every larger collision

For each fixed discrete choice of the original tree path, the
grouping of its exchanges by limiting time and the positive
terms of (7), the allowed $v$ are in the image of a smooth map
from the $r-1$ free times and at most $k$ positive real weights.
Indeed (7) gives $v_j$ explicitly, since all $c_p$ and $T_j$
are smooth in those times. If $r<m$, or fewer than $k$
weights remain, the domain dimension is strictly below $2k$.
Such images have Lebesgue measure zero, for instance by
covering the domain by countably many compact boxes on which
the maps are Lipschitz. There are only finitely many discrete
choices. Thus for almost every $v$ we have $r=m$ and exactly
$k$ weights. The visible visits now give a geodesic, and
each group of exchanges has precisely two odd-degree points.

A nonempty forest with just two odd-degree points is a single
path, apart from isolated vertices. Write $E$ for the pair of
endpoints in each group. A point $p$ occurs once at its own
event $F$ and twice at every event $E$ whose path uses it
internally. Thus it has exactly $(d_p-1)/2$ such internal uses.
The zeros limiting to the time of $E$ for $p$ can only come
from these internal uses. For clarity, in the exponential
formula a single jump at the time of $F$ leaves a simple zero
or pole there, and the numerator of its Cayley transform is
nonzero there. At an internal use, two opposite jumps
coalesce, giving one common linear factor of the limiting
numerator and denominator. The numerator after the transform
has just a simple zero there, since the reduced single-jump
transform has none on the boundary. This reasoning uses the
full period, so one opposite pair of boundary zeros corresponds
to one zero of $f_p$ in (3). A pair already collapsed before
the limit would lose degree and is excluded by the $k$
positive weights. Hence each internal use supplies exactly
one term of (7).

For each internal use of $p\in F$ at $E$ draw $E\to F$ and
label it by $p$. This graph on $m$ events is connected.
Indeed, paths in the original tree meeting at a point $p$
are connected via the event with endpoint $p$. The number
of arrows is $k=m-1$, so it is a tree, with no multiple
edges. This proves (2).
