# Coupling consecutive spheres and the eleven-set theorem

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two results

1. **Every antipodal two-coloring of the eleven-sets on 22 points
   admits a shortest path to a complement with just one change.**
   A step exchanges one point for another. This gives the
   [directed cut](Cut-Paths.md#relation-to-instability-in-consensus)
   at rank ten for arbitrary signs. The argument also gives a
   second proof for ten-sets on twenty points.
2. For any two-coloring of the $m$-sets on $2m$ points, there is
   a distribution on shortest paths from a uniform set to its
   complement with mean number of changes at most
   $$
                   \left(\sqrt{\pi/2}+o(1)\right)\sqrt m .
   $$
   There is an explicit finite bound below. In particular, for
   $KG(2k+2,k)$, as $d$ grows, demand $d+e(S)$, $1\le d\le k$,
   has exact price $2d+2+\sum_i e_i$ with arbitrary nonnegative
   integral weights supported on up to
   $(16/\pi-o(1))d^2$ points.

The construction uses a complete bipartite graph to go from one
sphere to the next. It takes the optimal coupling of the two color
frequencies on this graph and retains the **uniform** marginal on
each sphere. This allows a shortest-path estimate for short blocks
at either end of the path.

## The sphere inequality

Color the $m$-sets on $2m$ points arbitrarily. Write $p_j$ for the
probability of different colors at distance $j$, and $G_j$ for the
mean minimum number of changes on a shortest path between such
endpoints. The pairs are uniform. Put $n=m+1$. For each $(m-1)$-set
$S$, let $a_S$ count its extensions of color one among the $n$
possible. Define
$$
 \Delta_r(a)=\sum_y\frac{\binom ay\binom{n-a}{r-y}}{\binom nr}
                   \frac{|ny-ra|}{r(n-r)}\qquad (1\le r<n).
$$
Then for $i,j\ge0$ and $i+j\le m$,
$$
              G_m\le G_i+G_j+
                      \mathbb E_S\sum_{r=i+1}^{m-j}\Delta_r(a_S). \tag{1}
$$
Here $S$ is uniform. This also bounds the expected cost of paths
between uniform starting sets and their complements.

Fix a center $X$. A coupling of the uniform spheres at radii $r-1,r$
is obtained as follows. Choose independently uniform $A\subset X$
of size $r$ and $B\subset X^c$ of size $r-1$. Put
$S=(X\setminus A)\cup B$. Take one extension $S+x$ with $x\in A$
and another $S+y$ with $y\in X^c\setminus B$. These are at the
two required radii, and **every pair of choices is adjacent**.
Use a coupling with uniform individual choices and the least
possible probability of color disagreement. This probability is
the absolute difference of the two proportions of color one.
Indeed couple the common masses in each color first and distribute
uniformly inside the chosen color classes.

By symmetry the two sets are uniform in their respective spheres
for every fixed $X$. Now take $X$ uniform. Conditional on $S$,
the extensions allowed on the first side are a uniform $r$-subset
of the $n$ extensions. Thus the disagreement probability is
$\Delta_r(a_S)$, with $y$ in the sum counting color one in this
$r$-subset.

For fixed $X$ concatenate the couplings by using their conditional
transition probabilities. The result goes from $X$ to $X^c$ by a
shortest path since the radius increases by one throughout.
Use a minimum-cost shortest path for the first $i$ steps with the
same endpoints, and likewise for the last $j$. Distances from
$X^c$ are $m$ minus distances from $X$, so averaging over $X$
gives (1). For a prefix ending at distance $t$ one similarly has
$G_t\le G_i+\mathbb E_S\sum_{r=i+1}^t\Delta_r(a_S)$ for $i\le t$.

## The square-root range

Let $p=a/n$. The hypergeometric count $Y$ in $\Delta_r$ has variance
$r(n-r)p(1-p)/(n-1)$. Consequently
$$
 \Delta_r(a)\le\frac{n\sqrt{p(1-p)}}{\sqrt{(n-1)r(n-r)}}.
$$
One can also evaluate the mean exactly. For $b=\lfloor rp\rfloor$,
$$
     \Delta_r(a)=
      \frac{2(a-b)(r-b)}{r(n-r)}\Pr(Y=b).
$$
Indeed sum $(ny-ra)\Pr(Y=y)$ for $y>b$ using
$ny-ra=y(n-a-r+y)-(a-y)(r-y)$. The two parts telescope by
the ratio of consecutive probabilities. Double the result since
$nY-ra$ has mean zero.

Uniformly as $n$ grows,
$$
 \max_{0\le a\le n}\sum_{r=1}^{n-1}\Delta_r(a)
                       =\left(\sqrt{\pi/2}+o(1)\right)\sqrt n.    \tag{2}
$$
To see this take any sequence $a/n\to p_0$. When $0<p_0<1$,
Stirling's formula at $b=rp+O(1)$ gives
$\Pr(Y=b)\sim(2\pi\operatorname{Var}Y)^{-1/2}$
uniformly with $r/n$ in compact subintervals of $(0,1)$.
Thus $\sqrt n\,\Delta_r(a)$ tends there to
$\sqrt{2p_0(1-p_0)/\pi}/\sqrt{t(1-t)}$ at $t=r/n$.
For $p_0=0,1$ the variance bound gives the same limit zero.
The contribution from $r/n$ within $\delta$ of either end to
the sum divided by $\sqrt n$ is $O(\sqrt\delta)$ by that bound.
Integrate over $0<t<1$ to obtain $\sqrt{2\pi p_0(1-p_0)}$.
Maximize by taking $p_0=1/2$, using subsequences for the upper
bound. This proves (2).

For the price, a saving of one name on $KG(2m,m-1)$ would give
an antipodal signing for which every shortest path to a complement
has at least $2d+1$ changes by the
[Hamming length bound](Three-Spare-Paths.md#paths-with-three-changes).
One may first reduce to any dimension $t\le m$ satisfying
$2t-1\ge|\{i:e_i>0\}|$ by the
[median construction](Johnson-Medians.md#reduction-to-the-marked-ground-and-one-extra-coordinate).
Every lifted shortest path uses each weighted point just once, and
any repetitions of unweighted points are free in the
[Hamming count](Johnson-Trees.md#which-repetitions-cost-anything).
So it suffices that the finite maximum in (2) at $n=t+1$ be
strictly less than $2d+1$. Use $t=m$ if smaller than the reduction
dimension. This proves the claimed asymptotic range, taking
$t\le(8/\pi-o(1))d^2$ with sufficient margin. The upper bound
uses the ordinary Kneser construction with added stars.

## A change forced on every coordinate pair

In dimension ten the
[first four-exchange inequality](Four-Exchanges.md#two-four-step-inequalities)
gives, for **arbitrary** signs,
$$
       G_4\le (21+38p_1+p_2+11p_3+15p_4)/48
                    \le 1.1545.
$$
The last bound uses all eleven levels in the
[Johnson spectrum](Loaded-Paths.md#spectrum-of-one-name).
Here the maximum of $\Delta_5(a)+\Delta_6(a)$ is $40/77$ at
$n=11$. By (1) with $i=j=4$,
$$
                         G_{10}\le 2(1.1545)+40/77<2.83.         \tag{3}
$$
In particular this reproves the [antipodal theorem for ten-sets](Five-Exchanges.md#theorem).

Now let $f$ be antipodal in dimension eleven. Suppose no shortest
path to a complement has just one change. For a pair of points
$u,v$ let $z(A)$ record whether $f(A+u)\ne f(A+v)$ on the ten-sets
$A$ of the remaining twenty points, and put $q=\mathbb E z$.
Apply (3) in the slice $A+u$. After a ten-step path from $A+u$
to $A^c+u$, exchange $u$ for $v$ to reach the full complement.
Here $A^c$ is taken inside the twenty points. Every such path
must have at least three changes. Thus for **each** coordinate pair
$$
                         q>0.17 .                               \tag{4}
$$

The sign $1-2z$ is even at complements and has squared mass
$4q(1-q)$ outside the constants. For every positive even level of
the ten-set spectrum, $b_2(j)\ge76/225$. Therefore the probability
that two values of $z$ at distance two differ is at least
$$
       (76/225)\,4q(1-q)\ \ge\ (1292/5625)(1-q).
$$
Average over $u,v$. The mean $q$ is $p_1$ for $f$. There is a
useful local expression for the left side. Choose a uniform core
of eight points and a uniform six-set outside. Color its triples
by adjoining the core and write $C_i$ for the numbers of unordered
disagreeing pairs at distances $i$ among these triples. Then
$$
                \mathbb E\left[\frac{C_3(10-C_3)}{45}
                       -\frac{1292}{5625}(1-p_1)\right]\ge0.    \tag{5}
$$
Indeed the comparison of $z$ at two ten-sets with common eight-set
uses two further disjoint pairs among the six points besides
$u,v$. The four resulting triples consist of two different
complementary pairs. By symmetry those pairs are uniform among
the 45 choices. The two values of $z$ are different just when
exactly one of those complementary pairs disagrees, giving (5).

## Closing the eleven-set case

Write $c_i=C_i/90$ for $i=1,2$, and $c_3=C_3/10$. Put
$$
     (d_1,d_2,d_3,d_4)=(5460,-13246,3342,6250)/10000.
$$
For $0\le y\le4$ let $H(y)$ be respectively
$2861,9280,5911,9280,2861$ divided by $10000$.
On a colored six-set let $\bar H$ average $H(y)$ over these
thirty choices: take each pair of points and count color one
on the four triples containing that pair, or on the four triples
avoiding the pair.

On the full layer we have
$$
                   \mathbb E_S\sum_{r=5}^7\Delta_r(a_S)
                             \le \mathbb E\bar H .                \tag{6}
$$
Indeed a uniform pair in the six-set together with the eight-point
core gives a uniform ten-set $S$. The four further points sample
four of its twelve extensions without replacement. For every
$a=0,\ldots,12$,
$$
     \sum_{r=5}^7\Delta_r(a)\le
     \sum_y H(y)\binom ay\binom{12-a}{4-y}/\binom{12}4 .
$$
The triples avoiding the pair give the same mean by taking full
complements since $f$ is antipodal and $H(y)=H(4-y)$.

Use the [marked square rule and classes](Four-Exchanges.md#two-four-step-inequalities).
The score $w$ of a marked three-cube is given by the array of the
same name in the [checker](sphere_coupling.cpp), divided by $10000$.
Write $\bar w$ for its expectation on a uniform matching of a
colored six-set with the indicated independent marks. The local
inequalities needed are as follows.

* On every four-cube, with arbitrary admissible marks, the sum
  $T$ of the eight marked opposite costs and the corresponding
  count $C$ of differently colored opposites satisfy
  $$
                       2T\le d_4 C+\sum_{F}w(F),                 \tag{7}
  $$
  with $F$ ranging over the eight facets.
* On every colored six-set one has
  $$
    \bar w+\bar H+0.3312\left(
       \frac{C_3(10-C_3)}{45}-\frac{1292}{5625}(1-c_1)\right)
                   \le 2.865+\sum_{i=1}^3 d_i c_i.               \tag{8}
  $$

Averaging (7) gives $2G_4\le d_4 p_4+\mathbb E\bar w$, since all
marked costs are achieved on shortest paths. Average (8) using
(5) and combine (1) and (6) to get
$$
               G_{11}\le 2.865+\sum_{i=1}^4 d_i p_i
                            \le 2.865+0.13<3.
$$
Here $\sum_i d_i b_i(j)\le0.13$ on all six odd levels of the
eleven-set spectrum. This contradicts the assumption preceding
(4), proving the theorem.

## Integer replay

The [checker](sphere_coupling.cpp) uses the common marked-cube
enumerator in [four_exchanges.cpp](four_exchanges.cpp).
For the ten- and eleven-set numerical spectral bounds it rounds
the summands upwards in units of $1/10000$ and keeps the multiplier
48 outside the ten-set sum. It uses integer cross multiplication
for the even-level estimate and the hypergeometric means. It
checks (7) on all marked four-cubes up to the indicated symmetries
and (8) on all $2^{19}$ triple colorings up to color reversal.
The two slack denominators are $10000$ and $16200000\cdot10000$.
Run from this folder.

~~~sh
g++ -std=c++17 -O3 sphere_coupling.cpp -o /tmp/sphere-coupling
leancap-run /tmp/sphere-coupling
# dimension 10 maximum ceiling sum 343991
# dimension 11 maximum ceiling sum 1275
# four-cubes: 222 sign orbits, 17109811 markings, least slack 0
# six points: 524288 patterns, least slack 229279680
~~~
