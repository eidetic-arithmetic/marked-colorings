# A winding test for two names

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Let two binary labels on the $m$-subsets of $[2m]$ be opposite at
complements, with $m\ge2$. An edge of the Johnson graph is
**simultaneous** if both labels change. The following test controls
how concentrated the simultaneous edges may be.

Choose any perfect matching and a uniformly random transversal $X$.
Count the unordered pairs of matching edges for which the following
event holds. Keeping the other $m-2$ points of $X$, consider all
six ways of choosing two points of the two matching edges. Among
the twelve Johnson edges on these six sets there is a simultaneous
edge. Write $V(X)$ for the number of successful pairs. Then
$$
                       \mathbb E\sqrt{V(X)}\ \ge\
                             \frac{4\sqrt2}{\pi^3}.              \tag{1}
$$
The matching is fixed throughout the expectation. More generally one
can just count pairs giving nonzero winding of the labels around
the corresponding square, with the convention below.

## A consequence for multiple labels

Take $M$ labels, each opposite at complements. Now use a **uniform
random matching**, then a uniform transversal. Write $V_{cd}(X)$ for
the count for labels $c,d$, and let
$$
 L=\mathbb E\#\{\{c,d\}:V_{cd}(X)>0\},\qquad
 J=\mathbb E_{YZ}\binom{D(Y,Z)}2
$$
where $YZ$ is a uniform Johnson edge and $D$ counts changed labels
from this list of $M$. Then
$$
          \frac{32}{\pi^6}\binom M2^2\le
                              12\binom m2\, L J.                \tag{2}
$$
Indeed sum (1) over label pairs and use Cauchy–Schwarz on the
nonzero counts. The sum of their expectations is at most
$12\binom m2 J$ by symmetry of the random six-set configurations
and the union bound.

For example, in a palette with edge budget $2s+1$ one can apply (2)
on a selected sublist if the omitted names already contribute $2s$
on most edges. If $J=O(m^{-1/2})$ and $L=O(1)$ the sublist has
$M=O(m^{3/8})$. The extra hypothesis on $L$ limits the number of
different label pairs witnessed near a transversal. Small $J$ alone
does not give this conclusion. A list of $\lfloor\sqrt m\rfloor$
distinct point indicators has $J=O(1/m)$.

## A cube estimate for forms

Identify the transversals with $\{-1,1\}^m$. Use normalized
expectations and put
$$
    D_i v(x)=\tfrac12(v(x)-v(x^i)),\qquad
    \mathcal L=\sum_i D_i ,
$$
where $x^i$ denotes a bit flip. On Walsh characters the multipliers
are membership of $i$ and degree, respectively. Take
$\mathcal L^{-1}$ zero on constants. For arrays $a_i$ taking
values in a Euclidean space we have
$$
       \mathbb E\left|\sum_i D_i\mathcal L^{-1}a_i\right|
            \le \frac\pi2\,\mathbb E\sqrt{\sum_i|a_i|^2}.       \tag{3}
$$
To see this, let $Q_q$ have multiplier $q^j$ at degree $j$.
For any test $v$ of pointwise norm at most one and fixed $x$,
write $\eta$ for independent signs with mean $q\in(0,1)$.
Expansion on characters gives
$$
       D_i Q_q v(x)=\frac{q}{1-q^2}\,
                      \mathbb E_\eta[(\eta_i-q)v(x\eta)].
$$
The centered, standardized signs are orthonormal, so
$\sum_i |D_i Q_q v(x)|^2\le q^2/(1-q^2)$ by Bessel. Integrate
the vector in $dq/q$ and use the triangle inequality. This bounds
$(\sum_i |D_i\mathcal L^{-1} v(x)|^2)^{1/2}$ by $\pi/2$.
Duality gives (3). In particular for mean-zero $u$,
taking $a_i=D_i u$ gives
$$
                   \mathbb E|u|\le
                   \frac\pi2\mathbb E\sqrt{\sum_i|D_i u|^2}.    \tag{4}
$$

Let $w_i(x)$ be any real antisymmetric edge values, meaning
$w_i(x^i)=-w_i(x)$, hence $D_i w_i=w_i$. Put
$$
         A_{ij}=D_i w_j-D_j w_i,\qquad
         P=\mathcal L^{-1}\sum_i D_i w_i,\qquad
         r_j=w_j-D_j P.
$$
Then commuting the multipliers gives
$r_j=\sum_i D_i\mathcal L^{-1} A_{ij}$, since $w_j$ has mean zero.
Applying (3) to the vector-valued rows of $A$ gives
$$
            \mathbb E\sqrt{\sum_j r_j^2}
                  \le \frac\pi2\mathbb E\sqrt{\sum_{i,j}A_{ij}^2}.
                                                                    \tag{5}
$$
Thus the distance of an edge field to a gradient is controlled by
the circulation around squares, with a dimension-independent
constant and the square root **inside** the expectation.

## Winding on the squares

Write the two labels as signs $f,g$ and put
$z=(f+\mathrm i g)/\sqrt2$. On each oriented Johnson edge $XY$
use an angle $w(X,Y)\in[-\pi,\pi]$ taking $z(X)$ to $z(Y)$.
For opposite points on the circle use $+\pi$ when the complementary
pair of $X$ precedes that of $Y$ in a fixed total ordering of these
pairs, and $-\pi$ otherwise. Adjacent sets are never complements.
The angles reverse on reversing an edge and are unchanged on
complementing both ends.

Restrict to the matched cube and put $w_i(x)=w(x,x^i)$. In (5)
the potential $P$ is invariant under full bit reversal, so
$u(x)=z(x)\exp(\mathrm i P(x)/2)$ is opposite at antipodes.
In particular $u$ has mean zero. Since
$u(x^i)/u(x)=\exp(\mathrm i r_i(x))$ we have
$|D_i u(x)|\le |r_i(x)|/2$. Combining (4) and (5),
$$
                 1\le\frac{\pi^2}{8}
                         \mathbb E\sqrt{\sum_{i,j}A_{ij}^2}.      \tag{6}
$$

For each $i<j$, $2A_{ij}$ is up to sign the circulation around
the square at $x$ in the two directions. It is a multiple of
$2\pi$ of absolute value at most $2\pi$. Indeed attaining $4\pi$
in absolute value would require four successive strict increases
or four successive strict decreases in the total ordering, in a
cycle. If the circulation is nonzero, the corresponding two
matching edges are counted by $V(X)$. To see this, the square
admits a fan of four triangles through the set taking both points
of the first matching edge and neither of the second. In the
absence of simultaneous edges all the triangle angles have
absolute value at most $\pi/2$, giving zero circulation on each
triangle and hence on the square. Thus
$\sum_{i,j}A_{ij}^2\le2\pi^2 V(X)$, proving (1) from (6).

## Keeping the exact coefficient on sparse squares

The winding test also controls a mixture of two different costs.
For an arbitrary square choose, independently of the corner from
which it is viewed, whether to put it in a list $B$ or in the
remaining list $C$. Write $B(x),C(x)$ for the numbers of incident
squares in the respective lists **with nonzero circulation**.
Then for $0<\epsilon\le\pi/2$,
$$
 1-\frac{4\epsilon}{3\pi}\ \le       \mathbb E B(x)+\frac{\pi^3}{4\sqrt2\,\epsilon}
                         \mathbb E\sqrt{C(x)}.                   \tag{7}
$$
In particular the first coefficient is sharp. Two distinct bit
indicators have one winding square per corner, so we can take
$B(x)=1$, $C(x)=0$ and let $\epsilon$ tend to zero.

Here is a useful mixed estimate at the level of the **edges**.
Suppose $w_i=p_i+q_i+D_i P$ with $P$ invariant under full bit
reversal. Then
$$
  1-\frac{4\epsilon}{3\pi}\ \le    \frac1\pi\mathbb E\sum_i |p_i|+
       \frac{\pi}{4\epsilon}\mathbb E\sqrt{\sum_i q_i^2}.       \tag{8}
$$
As before $u=z\exp(\mathrm i P/2)$ is odd, now with edge angle
$p_i+q_i$. On the circle of angles take a half-circle sign, one on
one half, minus one on the other. Replace the jumps by linear
interpolation across intervals of radius $\epsilon$ centered on
the two endpoints. Denote the resulting function by $\phi$. It
is opposite at antipodes, has total variation four, and has
Lipschitz constant $1/\epsilon$.

With $t$ uniform on the circle put
$g(x)=\phi(\arg u(x)+t)$. Its mean in $x$ is zero for each $t$,
and $\mathbb E_t g(x)^2=1-4\epsilon/(3\pi)$. For each $t$,
$$
         \mathbb E_x g^2=
           \mathbb E_x\sum_i D_i g\,D_i\mathcal L^{-1}g.
$$
Split the difference in $D_i g$ into successive angle increments
$p_i$ and $q_i$. The first increment, including the factor $1/2$,
has mean absolute value at most $|p_i|/\pi$ over $t$, by total
variation. The second has absolute value at most
$|q_i|/(2\epsilon)$. The multipliers in the last display satisfy
$$
    |D_i\mathcal L^{-1}g(x)|\le1,\qquad
    \sqrt{\sum_i |D_i\mathcal L^{-1}g(x)|^2}\le\pi/2.
$$
For the first inequality, $D_i Q_a g$ has norm at most $a$ by
conditioning on all noise bits except $i$, and we integrate in
$da/a$. The second inequality was established in proving (3).
These two bounds give (8).

To prove (7), split $A_{ij}=A^B_{ij}+A^C_{ij}$ according to the
two lists. Both terms are antisymmetric under flipping either
of $i,j$, since each square has the same assignment at all four
corners. Take
$$
  p_j=\sum_i D_i\mathcal L^{-1} A^B_{ij},\qquad
  q_j=\sum_i D_i\mathcal L^{-1} A^C_{ij}.
$$
Then (8) applies by the identity preceding (5). For the first term,
$D_i A^B_{ij}=A^B_{ij}$ and
$\|Q_a A^B_{ij}\|_1\le a^2\|A^B_{ij}\|_1$ by factoring out
$x_i x_j$ and averaging over the other bits. Thus
$\mathbb E\sum_j|p_j|\le\frac12\sum_{i,j}\|A^B_{ij}\|_1
=\pi\mathbb E B(x)$. For the second term (3) gives
$\mathbb E\sqrt{\sum_j q_j^2}\le(\pi^2/\sqrt2)\mathbb E\sqrt{C(x)}$,
as required.
