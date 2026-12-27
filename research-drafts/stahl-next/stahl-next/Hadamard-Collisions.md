# Few weighted directions via an orthogonal array

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For a perfect matching on $2k+2$ points, $k\ge2$, retain the
$k$-sets taking at most one point per pair and use disjointness
for adjacency. Give the points nonnegative integer weights of
sum $W$ supported on $t$ pairs. For an absolute $C$, whenever
the positive integer $d$ satisfies
$$
                       2d+1>C t^{3/4},
$$
the price of $d+e(S)$ is at least $W+2d+2$. For $d\le k$ this
is exact on the full ground by the usual upper bound and added
stars. In particular the conclusion there applies to weights
on any $2t$ points by choosing the matching accordingly.

The bound is independent of the total number of pairs. It
improves the asymptotic range of the
[staggered path bound](Staggered-Paths.md#theorem). We use only
$O(t)$ paid choices to control a vector averaging over **all**
paid choices. This permits us to impose further collision
conditions on that vector without knowing which names carry it.

## A test for signs of small mean

There are absolute $\eta>0,C_0$ with the following property.
Suppose the signs $f_c$ on a $t$-cube have odd integer sum $H$,
and on every edge in direction $i$ the number of changing signs
plus $|T_i H|$ is at most $2s_i+1$. Here $T_i$ averages over
bit $i$. Then
$$
   \#\{c:|\mathbb E f_c|\le\eta\}
                \le 2\sum_i s_i+C_0\sqrt t.                    \tag{1}
$$

In the [square-root tests](Square-Root-Threshold.md#tests-for-one-sign)
use $h=\operatorname{sgn} H$. We explain the adjustment giving
$B(f)\ge1$ for every sign with $|\mathbb E f|\le\eta$, where
$B(f)=\sum_i\mathbb E(|\partial_i f|-V_i\partial_i f)$.
The argument [near signed coordinates](Square-Root-Threshold.md#near-a-signed-coordinate)
already applies. For the signs outside this fixed neighborhood
and with $|\mathbb E f|\le1/2$, the mass on Walsh levels $\ge2$
is bounded below by an absolute $\kappa>0$. This is the
[affine projection argument](Staggered-Paths.md#opposite-corners-of-an-arbitrary-face).
Choose $\eta\le1/2$ with $\eta^2\le\kappa/8$.
If $B(f)<1$ the [smooth test](Square-Root-Threshold.md#a-smooth-test-when-the-energy-is-small)
applies with the same bounds on all errors. Its multiplier
$2(1-2^{-j})$ is zero at degree zero, one at degree one and at
least $3/2$ above degree one. Thus the main term in (5) there
is at least $1-\eta^2+\kappa/2$. Make the errors total less than
$\kappa/4$ by the [same choices of constants](Square-Root-Threshold.md#making-the-last-correlation-small),
a contradiction. Summing $B$ over all signs now proves (1),
since $B$ is always nonnegative and
$$
 \sum_i\big(\mathbb E|T_i H|+\mathbb E[V_i\partial_i H]\big)
                          \ge t-C_0\sqrt t
$$
by those tests.

## Controlling a vector from a short list

Suppose $W+2d+1$ names suffice. The case $t=0$ follows already
from [the initial range](sparse-directions.md#the-initial-range),
so assume $t\ge1$. Use the
[complementary palettes](sparse-directions.md#palettes), equalizing
the two weights in each pair to $s_i$. Write
$$
  N=2\sum_i s_i+2d+1,\qquad L_i=2s_i+1,\qquad b=t-2d-1.
$$
Call the $t$ specified directions paid and the others free.
For a paid choice $\alpha$ and free choice $z$ let
$F_\alpha(z)\in\{\pm1\}^N$ be the membership signs, so
$F_{-\alpha}(-z)=-F_\alpha(z)$. At fixed $z$ the paid cube
satisfies the hypotheses of (1), by the edge intersection
and union bounds. For a fixed paid choice, the map in $z$
[lifts to a finite tree](sparse-directions.md#palettes) with
steps of length at most one, and tree distance dominates
Hamming distance of the signs.

Fix $z$ temporarily and set
$$
  U_\alpha=\tfrac12(F_\alpha-F_{-\alpha}),\qquad
  \delta_\alpha=N-\|U_\alpha\|_2^2
                 =D(F_\alpha(z),F_\alpha(-z)),
  \qquad a(z)=\mathbb E_\beta F_\beta(z),
$$
where $D$ is Hamming distance and $\beta$ is uniform over the
paid cube. For all $\alpha,\beta$ we have
$$
 \left|\langle U_\alpha,U_\beta\rangle-
                   \sum_i L_i\alpha_i\beta_i\right|
                        \le b+\delta_\alpha .                  \tag{2}
$$
Indeed Hamming distance is at most the length of a paid path,
so $\langle F_\alpha,F_\beta\rangle\ge\sum_i L_i\alpha_i\beta_i-b$
because the sum of the paid $L_i$ is $N+b$. Replacing $F_\alpha$
by $U_\alpha$ loses at most $\delta_\alpha$, the number of
coordinates where the former has been replaced by zero.
Use also $-\alpha$ for the other inequality, then average with
the negated version for $-\beta$.

Take a list $\mathcal A$ of $l$ paid choices, $t\le l\le2t$,
whose $t$ coordinate functions are orthonormal for the uniform
distribution on the list. One may take any $t$ Walsh characters
on a binary group of order $l$, the next power of two at least
$t$. For uniform $\beta$ set
$$
            V_\beta=\mathbb E_{\alpha\in\mathcal A}
                               (\alpha\cdot\beta)U_\alpha.
$$
By Bessel's inequality applied on the list,
$$
     \mathbb E_\beta\|V_\beta\|_2^2
       =\sum_i\|\mathbb E_{\mathcal A}\alpha_i U_\alpha\|_2^2
       \le\mathbb E_{\mathcal A}\|U_\alpha\|_2^2\le N.
$$
The main term of (2) after multiplication by $\alpha\cdot\beta$
and averaging is $N+b$. Since
$\mathbb E_\beta|\alpha\cdot\beta|\le\sqrt t$, this gives
$$
  \mathbb E_\beta\langle V_\beta,U_\beta\rangle
     \ge N+b-\sqrt t\,(b+\mathbb E_{\mathcal A}\delta_\alpha).
$$
Use $\|U_\beta\|^2\ge 2\langle V_\beta,U_\beta\rangle-
\|V_\beta\|^2$. Also $a(z)$ is the mean of
$(F_\beta+F_{-\beta})/2$, whose squared norm is $\delta_\beta$.
Consequently
$$
  \|a(z)\|_2^2\le\mathbb E_\beta \delta_\beta
       \le 2(\sqrt t-1)b+2\sqrt t\,\mathbb E_{\mathcal A}
                                    \delta_\alpha.              \tag{3}
$$

## Clipping the mean at a simultaneous collision

Put $r=\lceil Kt^{3/2}\rceil$, $q=2l+r$, with $K$ a sufficiently
large absolute constant. For $p$ in the continuous cube on the
free bits, let $Z$ have independent bits with probabilities $p$
of being positive. The vector
$$
                    A(p)=\mathbb E_Z a(Z)
$$
is continuous and odd under $p\mapsto1-p$. Apply the continuous
odd scalar function $u\mapsto\operatorname{sgn}(u)(|u|-\eta/2)_+$
to each entry, obtaining $A'(p)$. Choose a linear map
$R:\mathbb R^N\to\mathbb R^r$ injective on each coordinate
subspace of dimension at most $r$, for instance with distinct
Vandermonde columns.

Impose $RA'(p)=0$ together with the $2l$ real equations from
[simultaneous tree collisions](sparse-directions.md#simultaneous-collisions)
for the list $\mathcal A$. These last equations equate the
barycenters at $p,1-p$ in a planar drawing of each tree.
All $q$ equations are continuous and odd. There is a solution
with at most $q$ nonintegral entries of $p$. If there are at
most $q$ free bits, take their center. Otherwise use the same
Borsuk–Ulam argument as for tree collisions, clipping $q+1$
independent linear forms at a time on the sphere of dimension
$q$.

In every free tree, including those outside the list, the
[variance estimate](sparse-directions.md#simultaneous-collisions)
about its barycenter at $p$ is at most
$\sum_j p_j(1-p_j)\le q/4$. Hence for $\alpha\in\mathcal A$
the common barycenter gives
$\mathbb E_Z\delta_\alpha(Z)\le\sqrt q$. From (3) and Jensen,
$$
      \|A(p)\|_2^2\le 2t^{3/2}+2\sqrt{tq}
            \le (2+2\sqrt{K+5})t^{3/2}.
$$
Choose $K$ large enough that $4(2+2\sqrt{K+5})/\eta^2<K$.
Then fewer than $r$ entries survive clipping, so injectivity
forces $A'(p)=0$. In particular every $|A_c(p)|\le\eta/2$.

Let $Z'$ be an independent copy of $Z$. The same variance bound
around each tree's own barycenter gives
$\mathbb E D(F_\beta(Z),F_\beta(Z'))\le\sqrt q$ for **every**
paid choice $\beta$. Therefore
$$
 \mathbb E_Z\|a(Z)-A(p)\|_2^2
  =\tfrac12\mathbb E\|a(Z)-a(Z')\|_2^2
  \le 2\mathbb E_{\beta,Z,Z'}D(F_\beta(Z),F_\beta(Z'))
  \le 2\sqrt q.
$$
For some $z$ at most $8\sqrt q/\eta^2$ names have
$|a_c(z)|>\eta$. Applying (1) on that paid cube gives
$$
              2d+1\le C_0\sqrt t+8\sqrt q/\eta^2=O(t^{3/4}).
$$
This proves the theorem.
