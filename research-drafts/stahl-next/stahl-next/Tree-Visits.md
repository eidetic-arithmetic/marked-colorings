# Exact signed counts at prescribed visits

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Local cancellations](Tree-Retractions.md#the-local-rules) ·
[Tree path weights](Tree-Path-Counts.md#the-signed-weight-of-a-tree)

## Fixing actual vertices in their order of visit

Use the [normalized signed measure on tree paths](Tree-Retractions.md#a-uniform-projection-to-geodesics)
in the middle Johnson graph on $n=2m$ points. Each path has
$l=n-1$ steps and ends at the complement of its starting vertex.
For any specified vertices
$$
         Y_0,Y_1,\ldots,Y_r=\bar Y_0
$$
and times $0=t_0<t_1<\cdots<t_r=l$, let $M(t)$ be the signed
mass of the paths visiting $Y_i$ at time $t_i$ for every $i$.
The sets are specified individually, including their orientations
within complementary pairs.

Put $D_i=Y_{i-1}\triangle Y_i$, $d_i=|D_i|/2$ and $D=\sum_i d_i$.
If two consecutive visits coincide the mass is zero by simplicity.
Otherwise the following rules hold.

* The mass vanishes unless each gap $t_i-t_{i-1}$ is either
  $2d_i$ or $2d_i-1$. Write $S$ for the set of gaps taking the
  shorter choice. Necessarily $|S|=q=2D-l$, an odd number.
* Write $M(S)$ for the mass at these times. For every
  $i_0<\cdots<i_q$ in $[r]$,
  $$
         \sum_{b=0}^q(-1)^b
           M(\{i_0,\ldots,i_q\}\setminus\{i_b\})=0.              \tag{1}
  $$
  Thus when the number of longer gaps is positive one can move
  any one of them, keeping the others fixed, and the alternating
  sum is zero.
* If $r$ is even then
  $$
        \sum_{0<t_1<\cdots<t_{r-1}<l}
                (-1)^{t_1+\cdots+t_{r-1}} M(t)=0.               \tag{2}
  $$
  No restriction on distances or on repeated points is needed in
  this cancellation.

There is also an [exact nonvanishing test](#the-incidence-forest)
for $M(S)$.

## The gap forms

Use the [reflection forms](Exchange-Forests.md#reflection-in-the-middle-exterior-power)
$A,J$ on the sphere, extended to the ball as there. Write
$E(x)=x$ for the radial vector field. On the sphere
$$
    A^{2d}=(-1)^d(dA)^d,\qquad
    A^{2d-1}=\frac{(-1)^{d-1}}{2d}\iota_E\big((dA)^d\big).
$$
Indeed $A^2=-dA$ there and $\iota_E dA=2A$ on the ball.
In contracting the power, each term therefore restricts to
the same multiple of $A^{2d-1}$.

The matrix $(dA)^d$ has support only on pairs at Johnson
distance $d$, since its terms perform $d$ disjoint exchanges.
At a pair $Y_{i-1},Y_i$ of that distance its entry is
$$
     \omega_i=\pm 4^{d_i}(d_i!)^2\bigwedge_{j\in D_i}dx_j .
$$
Indeed there are $d_i!$ orders of departures and $d_i!$ orders
of arrivals. The signs agree since permuting the departing
points among themselves or the arriving points among themselves
changes both the wedge coefficient and the matrix coefficient
by the same sign.

Insert the coordinate projections at the prescribed visits in
the integral of $\operatorname{tr}(J A^l)$ and divide by
$W(A)$. This computes the required mass by expanding the
tree paths. The matrix product now uses the displayed entries
for the gaps, proving the first rule. Put
$$
                 \theta_i=\frac{1}{2d_i}\iota_E\omega_i ,
                 \qquad d\theta_i=\omega_i .
$$
The last identity follows by homogeneity under radial dilation.
For $S$ as above the mass is a common factor times the sphere
integral of the product with $\theta_i$ in slots of $S$ and
$\omega_i$ elsewhere. Take the factors in increasing order of
$i$. Reversing their matrix order introduces only the common
sign $(-1)^{\binom q2}$, and the other signs in the gap formulas
contribute $(-1)^{D-q}$.

## Moving a long gap

By Stokes, $M(S)$ is therefore a common factor times
$$
           \sum_{i\in S}(-1)^{|\{j\in S:j<i\}|}
                            N(S\setminus\{i\}),
$$
where $N(U)$ is the integral on the ball of the same product
rule with $\theta$ in slots $U$ and $\omega$ otherwise.
The two possible orders of deleting any two indices cancel,
proving (1).

For (2), since $r$ is even, the sign of the time sum equals
$(-1)^{\sum_{i\in S}i}$. For fixed $U$ of size $q-1$ the
coefficient of $N(U)$ thus alternates over the choices of
$i\notin U$ in increasing order. There are $r-q+1$ choices,
even in number, proving (2). If there are no admissible times
the conclusion is immediate.

## The incidence forest

Make a bipartite graph $G$ on the $n$ points and $r$ gaps,
joining gap $i$ to every point of $D_i$. Call the gaps outside
$S$ long. Then $M(S)\ne0$ **if and only if**

* $G$ is a forest, and
* no two long gaps are in the same component.

There is then exactly one component $R$ with no long gap.
Write $D_R=\sum_{i\in R}d_i$, summing over its gaps, and
$f_j$ for the degree of point $j$. Every $f_j$ is odd since
the endpoints are complementary. Set $a=D-m\ge0$. The absolute
mass is
$$
      \frac{4^a\prod_i(d_i!)^2}{(n-1)!}
      \cdot\frac{D_R}{D}
      \cdot\frac{\prod_j(f_j-2)!!}
             {\displaystyle\prod_{i\in S}(2d_i)\,
                     n(n+2)\cdots(n+2a-2)}.                       \tag{3}
$$
The last rising product is empty for $a=0$, and $(-1)!!=1$.

To prove the test put $z_j=dx_j/x_j$ where all coordinates are
nonzero. Pull out $\prod_j x_j^{f_j}$ and the scalar constants
in the gap formulas. A short gap contributes up to sign the
differences from one chosen point of $D_i$ to all its other
points, wedged together. Indeed this is radial contraction of
the wedge of the $z_j$ there, since $z_j(E)=1$. A long gap
contributes these differences together with the chosen $z_j$.
The graph of all these differences is obtained by contracting
one edge incident to each gap. It is a forest exactly when $G$
is. A cycle gives dependent differences, and two extra $z_j$
in a component give a dependence along the intervening path.

For a forest the component count is $n+r-2D=r-q+1$. If the
long gaps are separated, the claimed $R$ is unique. In each
other component the differences and the extra $z_j$ wedge to
the coordinate volume in those variables, up to sign. In $R$
they give its radial contraction, by the
[tree wedge formula](Tree-Path-Counts.md#the-signed-weight-of-a-tree).
After restoring the coordinate factors the integrand on the
sphere is therefore a fixed nonzero signed constant times
$$
            \left(\sum_{j\in R}x_j^2\right)
                     \prod_j x_j^{f_j-1}
$$
times sphere area, summing here over the points of $R$. Indeed
contraction of Euclidean volume with the radial field in those
points alone uses its normal component $\sum_{j\in R}x_j^2$.
This proves nonvanishing.

By the [spherical moment calculation](Tree-Path-Counts.md#the-signed-weight-of-a-tree),
the mean of the product alone is the double-factorial numerator
divided by the rising product in (3). The extra quadratic factor
multiplies that mean by $\sum_{j\in R} f_j/(n+2a)=D_R/D$.
Using $|W(A)|=4^m n!\operatorname{vol}(\mathbb B^n)$ gives (3).

In particular at $D=m$ the gaps are disjoint, $q=1$, and
every choice of the single short gap gives absolute mass
$\prod_i(d_i!)^2/n!$. Its sign is positive by refining each
gap into elementary intervals of length two and the one
length-one interval, and using the
[uniform geodesic projection](Tree-Retractions.md#a-uniform-projection-to-geodesics)
after rotating the length-one interval to the end and
complementing the sets moved past that end.
