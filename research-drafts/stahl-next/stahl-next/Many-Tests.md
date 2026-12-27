# A waist for many simultaneous odd tests

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Two-dimensional estimate](Palette-Waist.md) · [Two labels at a corner](Frequent-Corners.md)

## A logarithmic dependence on the number of tests

Use a fixed matching cube of dimension $n$ on a middle
Johnson layer with the sign palette $f$, designations
and corrected values $Y=(f-g)/2$ of the
[planar estimate](Palette-Waist.md#the-estimate).
The exchange bound is $2s+1$ and the signs are opposite
on opposite cube corners. Recall
$$
 a_i(x)=e_i(x)+e_i(x^i),\qquad
     J=\mathbb E\sum_i a_i^2,\qquad
     J\le8sQ,\qquad Q=\mathbb E\sum_i e_i ,
$$
where $e_i$ counts the errors in the designations on pair $i$.

Take any $K\ge1$ odd real functions $Z_j$ of the corrected
values, each Lipschitz with constant at most one for the
sum distance. Write $Z(x)$ for their vector evaluated at
$Y(x)$ and $L=\log(2K)$. For $8\le r\le\sqrt n$, put
$$
             p=\Pr\{\|Z(x)\|_\infty<r\}.
$$
Then, with an absolute constant,
$$
   \boxed{1\ll \frac{\sqrt n}{r}\,p+
       \frac{L\log(2r)}r\sqrt J+
       \left(\frac{L\log(2r)}r\right)^2(\sqrt{nJ}+J).}          \tag{1}
$$
In fact the argument allows **different** functions at
different cube vertices, provided $Z$ is odd, changes in
maximum norm by at most $1+2a_i$ along an $i$-edge, and
traces stays and immediate reversals around every square
of clean edges ($a=0$ on all four sides). These properties
hold in the present setting by the
[clean square argument](Palette-Waist.md#clean-squares-and-a-planar-form).
The estimate averages over any law of matching cubes and
designations, even when the functions are chosen after
fixing them, with $J,p$ averaged too.

In particular for
$$
        C L\log(2n)\big((nJ)^{1/4}+\sqrt J+1\big)
                       \le r\le\sqrt n
$$
with $C$ sufficiently large, one has $p\gtrsim r/\sqrt n$.
For a fixed number of functions this is a linear lower
bound at zero. With bounded $s$ and $Q=O(\sqrt n)$ the
threshold is $O(L n^{3/8}\log(2n))$. The estimate still
gives a power range for $K$ as large as $\exp(n^\alpha)$
for any fixed $\alpha<1/8$. In (1) the two factors
$\log(2r)$ can be replaced by $\log(2+\min(r,s))$
under the displayed hypothesis on $a_i$ from actual
designations. Thus bounded $s$ permits the smaller
threshold $O(Ln^{3/8})$.

## Random scores

Let $v_j\ge0$ be fixed. Give the $K$ competitors scores
$v_j+\xi_j$ where the $\xi_j$ are independent exponentials
of rate $\lambda=8L/r$. Add an extra competitor, with score
$T_0$ uniform on $[r/2,3r/4]$ independently of the other
scores. In proving the gap estimates fix its value.
Condition on $\max_j\xi_j\le r/4$. This event has
probability at least $1-K\exp(-2L)\ge3/4$. We need two
bounds, with order statistics written $V_1>V_2>V_3$ in
decreasing order. Conditions on $V_3$ are taken as false
if there are fewer than three competitors. For $0<h\le H$,
$$
 \begin{aligned}
  \Pr(V_1-V_2\le h)&\ll\lambda h,\\
  \Pr(V_1-V_2\le h,\ V_1-V_3\le H)&\ll\lambda^2 hH.             \tag{2}
 \end{aligned}
$$
It suffices to prove these before conditioning. For the
first, assume $\lambda h\le1$ and fix all but one random
score $j$. Write $T$ for the maximum of the fixed scores,
including the extra competitor. In $[T-h,T+h]$ the
density of score $j$ is at most
$e\lambda\Pr(v_j+\xi_j\ge T)$ by the exponential formula.
Sum over $j$ since at least one of the top two is random
and the winning probabilities sum to at most one.

For the second bound suppose $\lambda H\le1$, since
otherwise the first bound suffices. First consider both
top competitors random, say $j,k$. Fix all others, with
maximum $T$. Both scores are in $[T,T+H]$ and within $h$
of one another. The integration area is at most $2hH$.
If instead the fixed competitor is in the first two, take
$j$ to be the other one and $k$ the third. Now $T=T_0$,
$j$ is within $h$ of $T$ and $k$ within $H$ of $T$. The
area is at most $4hH$. In both cases the density bound
on $[T-H,T+H]$ costs at most
$$
          e^2\lambda^2\Pr(v_j+\xi_j\ge T,\ v_k+\xi_k\ge T).
$$
After averaging and summing over ordered pairs the
probabilities total at most two. This proves (2).

## An odd label chosen by the winner

Use one common draw of all the $\xi_j$ over the whole cube,
taking $v_j=|Z_j(x)|$ at $x$. The signed code at $x$ is zero
if the fixed competitor wins, and otherwise the index of
the winner times the sign of its $Z_j$. Ties have probability
zero. A winning coordinate has $|Z_j|\ge r/4$ and the code
is odd. Use the complex value $\zeta$ equal to the sign of
the code, zero included. On an edge use the following angle
$w$ between the two codes.

* If both codes are nonzero with different absolute values
  and different signs, use $\pi$ when the absolute values
  increase and $-\pi$ when they decrease.
* In all other cases use zero.

This rule is antisymmetric and unchanged by negating both
codes. Only transitions between zero and nonzero and
transitions between exact opposite nonzero codes can give
an error
$$
                  b_i(x)=|\zeta(x^i)-e^{\mathrm i w_i(x)}
                                             \zeta(x)|>0.
$$
A change of winning competitor on an edge with length bound
$l_i=1+2a_i$ requires $V_1-V_2\le2l_i$ at either endpoint.
A reversal of sign at a fixed winning index requires
$l_i\ge r/2$. In particular on a clean edge ($l_i=1$),
an error requires a zero code at one end. Charge it to
that end, which has $\|Z\|_\infty\le3r/4$.

For the other edges charge each error at either endpoint.
At a given corner $x$ let $b^*(x)$ be the array of errors
charged there. We obtain
$$
           \mathbb E_{x,\xi}|b^*(x)|_2
             \ll (\sqrt n/r)\,p+
                            \lambda\log(2r)\sqrt J.            \tag{3}
$$
Indeed for a clean charge at $x$, $T_0$ must lie within one
of $\max_j(v_j+\xi_j)$. All clean charges share this
requirement, of probability $O(1/r)$ by averaging $T_0$.
This factor multiplies the bound $2\sqrt n$ for their norm.
For the others group
$l_i$ by the least dyadic upper bound $d=1,2,4,\ldots$,
capping $d$ at the first power of two at least $r$.
In any range the number
of unclean directions is $O(J(x)/d^2)$ with
$J(x)=\sum_i a_i(x)^2$. The probability of any charge in
the range is $O(\lambda d)$ by (2) or the trivial estimate
when $d\ge r/2$. Multiplying by the bound on the norm and
summing the $O(\log(2r))$ ranges proves (3). For the original
designations we have $l_i\le1+8s$, giving the stated
reduction in the number of ranges here and below.

## Two nearby gaps on a square

Let $D_i=(I-\operatorname{flip}_i)/2$ and
$A_{ij}=D_i w_j-D_j w_i$, half the circulation up to sign.
A nonzero circulation requires at least one unclean edge
and at least three distinct codes, since with just two
codes the angle rule telescopes. Also there must be a
change of code in each direction, since otherwise the two
steps in the other direction cancel.

Select a largest $l$ among the four edges, then select
a code-changing edge in the perpendicular direction.
Assign the square to their **common corner**. At this
corner write $d,h$ for the dyadic upper bounds on their
length bounds as in the previous section, $d\ge h$, with
the same final range. In particular the first edge is
unclean. For a fixed corner and pair of ranges, the
probability that **any** square can be charged there is
$$
                              O(\lambda^2 dh).                 \tag{4}
$$
To see this, if $h\ge r/2$ use the trivial estimate.
Otherwise the second edge changes winner, giving the common
requirement $V_1-V_2\le2h$ at the corner. When $d\ge r/8$
the first bound in (2) suffices. When $d<r/8$ every vertex
is within $2d$ in maximum norm of every other vertex
of this square. No index can win at two vertices with
opposite signs. Thus at least three competitors win.
Each of them has score at the charged corner within $4d$
of its top score, so $V_1-V_3\le4d$ there. Apply the
second bound in (2).

Let $H_{ij}$ keep $A_{ij}$ only at the assigned corner,
using the same corner in both orders. Since $|A_{ij}|\le2\pi$,
the matrix norm at $x$ for one pair of ranges is at most
$$
           C\frac{\sqrt{J(x)}\,\sqrt{n+J(x)}}{dh}.
$$
Indeed the first edge has $O(J(x)/d^2)$ possibilities, the
other $O((n+J(x))/h^2)$. Multiply by (4) and sum over the
ranges to obtain
$$
          \mathbb E_{x,\xi}|H|_2\ll
          \lambda^2\log^2(2r)(\sqrt{nJ}+J).                    \tag{5}
$$

## Winding

For any fixed draw, the
[one-corner winding proof](Palette-Waist.md#testing-at-small-values-as-well)
gives
$$
                \mathbb E_x|\zeta|^2\ll
                      \mathbb E_x|b^*|_2+\mathbb E_x|H|_2 .
$$
Indeed with $\mathcal L=\sum_iD_i$ and
$P=\mathcal L^{-1}\sum_iD_i w_i$ use the odd function
$\zeta e^{\mathrm i P/2}$. In the resulting test against
its gradient after applying $\mathcal L^{-1}$, the norm of
component $i$ is the same at both ends of the edge.
Thus moving the edge errors to the charged ends costs at
most a factor of two. The square term uses exactly the
assigned matrix in that proof.

Averaging now gives (1) by (3),(5), since
$\mathbb E|\zeta|^2\ge1-p$ and $\sqrt n/r\ge1$.
For $r>\sqrt n$ with $r\ge8$ the same proof gives (1) with
$1-p$ in place of the left side.

## Consequence for covering the image

For $N=2ns+\Delta$, $\Delta>0$, we have $\|Y\|_1\ge\Delta/2$.
If $K$ sum balls of radius $\Delta/8$ cover all the values
of $Y$, then
$$
       \Delta\ll \log(2K)\log(2n)
                           \left(1+(nJ)^{1/4}+\sqrt J\right).  \tag{6}
$$
Indeed for each center $y_j$ use the test
$Z_j(Y)=\langle\operatorname{sign}(y_j),Y\rangle$ with sign
zero at zero. In the ball it is at least
$\|Y\|_1-2\|Y-y_j\|_1\ge\Delta/4$. Thus $p=0$ for
$r=\Delta/4$. For $\Delta<32$ the result is immediate.
Otherwise use (1) and its stated extension, noting that
$\Delta\le n$ by the edge bound along a cube path to the
opposite corner.
