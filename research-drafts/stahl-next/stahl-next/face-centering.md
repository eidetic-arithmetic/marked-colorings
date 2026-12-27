# Centering the derivatives on random faces

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Fix a perfect matching of $2k+2$ points, $k\ge2$, and keep only the
$k$-sets choosing at most one point per pair. Put arbitrary nonnegative
integer weights of total $W$ on the points. For $d$ a positive integer,
the price of $d+e(S)$ is at least $W+2d+2$ whenever
$$
                    2d+1\ge 11(k+1)^{2/3}.
$$
For $d\le k$ this is exact, also on the full ground. The upper bound
is the Kneser coloring with added stars. Thus the possible normalized
folds left open at $2k+2$ points are confined to a sublinear initial
interval, uniformly in all the marks. For small ranks there is a
[separate bound](paired-steps.md#theorem) covering $k\le4d+1$.
Indeed at fold $qk-r$ take $d=k-r$ and add $q-1$ to the weight
of each point, giving price $q(2k+2)-2r$ plus the original weights.
All these conclusions also hold on the matching restriction itself.

Here is the estimate with a free parameter. Set $m=k+1$. For every
$0<\eta<1$ a saving to $W+2d+1$ implies
$$
   2d+1\le \frac{L+\epsilon m}{1+\epsilon},\qquad
   L=\frac{1}{1-\eta}\max_{1\le j\le m}j(1-\eta)^{j/2},
   \qquad \epsilon=\frac{5\eta+16\sqrt\eta}{1-\eta}.             \tag{1}
$$
Taking $\eta=1/(4m^{2/3})$ gives the theorem. Indeed the maximum in
$L$ is at most $2/(\mathrm e\eta)$ by $1-\eta\le\exp(-\eta)$.
After multiplying top and bottom by $1-\eta$ and dividing the top
by $m^{2/3}$, the bound is
$$
      \frac{8/\mathrm e+8+(5/4)m^{-1/3}}{1+8m^{-1/3}+m^{-2/3}}
                         <11.
$$

## The inequality on signs

Use the uniform cube $\{-1,1\}^m$, with $x^i$ denoting a flip.
Write $T_i F=(F(x)+F(x^i))/2$ and
$\partial_i F=x_i(F(x)-F(x^i))/2$.
For a sign $f$, let $I_i(f)=\mathbb E|\partial_i f|$,
$I(f)=\sum_i I_i(f)$ and $C(f)=I(f)-1$.
Write $J(H)=\sum_i\|T_i H\|_1$.

For **any** collection of odd signs with odd-integer-valued sum
$H=\sum_c f_c$ we prove
$$
                  J(H)+(1+\epsilon)\sum_c C(f_c)\ge m-L.          \tag{2}
$$
A sign is odd if $f(-x)=-f(x)$. Signs of individual coordinates may
be included freely since $C(\pm x_i)=0$. In particular (2) allows
subtracting an integer linear form, subject to the indicated parity.

To apply this, equalize the weights in each pair by adding stars
at the lighter point. With common weights $s_i$ the presumed number
of names is $N=2r+1$, $r=d+\sum_i s_i$. Use the
[odd signs of the names](matching-cube.md#from-a-coloring-to-signs),
positive on the endpoints of all edges assigned that name.
If $D_i$ names change on an edge, both that edge and its opposite
need $r-s_i$ common positive names. Consequently
$$
             D_i+|T_i H|\le1+2s_i,
       \qquad J(H)+\sum_c C(f_c)\le m-2d-1.
$$
Substituting into (2), using $J(H)\ge0$, gives (1).

## A random face and its centered tests

Put $p=1-\eta$. Keep each coordinate independently with probability
$p$ in a set $R$ and choose uniform values for the kept bits. Let $X,Y$
be independent uniform completions of this face. Unconditionally both
are uniform, and in each coordinate they are coupled by copying the
same bit with probability $p$ and drawing independently otherwise.

For direction $i$ take expectations conditional on $i\in R$, denoted by
$\mathbb E_i$. A test $V_i$ is a function of the face and $X$ of
absolute value at most one with mean zero conditional on the face.
In particular it has zero correlation with every function of $Y$.
For any such tests we show below that for an odd sign $f$
$$
                \sum_i\mathbb E_i [(\partial_i f)(X)V_i]
                       \le (1+\epsilon)C(f).                       \tag{3}
$$

First choose the tests for $h=\operatorname{sgn}H$. On a fixed face
write $a,b$ for the probabilities that $\partial_i h$ is $1,-1$
respectively. On nonzero entries take $V_i$ of the same weak sign as
$\partial_i h$, maximizing correlation subject to centering. The result is
$$
            a+b-\delta_i,\qquad \delta_i=\max(2a-1,2b-1,0).
$$
Indeed use the derivative itself, balance its mean first on the zeros,
then reduce the magnitude on the more frequent nonzero sign as needed.
Pointwise,
$$
            |T_iH|+\partial_i H\cdot V_i\ge
            |T_i h|+\partial_i h\cdot V_i.
$$
On a sign change this follows from the chosen weak sign. Otherwise
$|T_iH|\ge1+|\partial_iH|$. Thus the sum of the terms on the left,
averaged as above, is at least $m-\sum_i\mathbb E_i\delta_i$.

To bound this loss fix $R$, and let $u$ on its cube of kept bits be
the average of $h$ over the other coordinates. For $i\in R$, if
$\delta_i>0$ the two values of $u$ at the ends of this $i$-edge
have opposite signs and magnitude at least $\delta_i$. Indeed for
the same random remaining bits the more frequent change occurs
with probability $(1+\delta_i)/2$. Consequently, writing
$\mathcal L_R=\sum_{i\in R}(1-T_i)$ and taking either sign at zero,
$$
      \sum_{i\in R}\mathbb E[\delta_i\mid R]
          \le \langle\operatorname{sgn}u,\mathcal L_Ru\rangle
          \le \|\mathcal L_R u\|_2 .
$$
For the first inequality the contribution along any edge is
nonnegative, and on a sign change it is the mean absolute value of
the two ends. Average over $R$ and use Cauchy–Schwarz. In Walsh
coordinates a term indexed by $A$ survives averaging in $u$ exactly
if $A\subseteq R$, and then has multiplier $|A|$ in the Laplacian.
It follows that
$$
 \sum_i\mathbb E_i\delta_i
       \le p^{-1}\Big(\sum_A |A|^2p^{|A|}\widehat h(A)^2\Big)^{1/2}
       \le L .
$$
Summing (3) over the names now proves (2).

## A bounded vector field for one sign

It remains to prove (3). Write $U_i=\partial_i f$ and
$\chi_A(x)=\prod_{i\in A}x_i$. Define
$$
       g_i(x)=\sum_{A\ni i}\frac{\widehat f(A)}{|A|}
                            \chi_{A\setminus\{i\}}(x).
$$
Orthogonality and oddness give
$$
       \sum_i\mathbb E[g_i U_i]=1,\qquad
       C(f)=\sum_i\mathbb E[|U_i|-g_iU_i].
$$
We have $|g_i|\le1$ and for any set $B$ of coordinates, pointwise,
$$
                         \sum_{i\in B}|g_i|\le\frac\pi2\sqrt{|B|}.
                                                                    \tag{4}
$$
Indeed $g_i(x)=\int_0^1\mathbb E U_i(Z)\,dq$ where the signs $Z_j$
are independent of one another with means $qx_j$. This follows on
each Walsh monomial and gives the individual bound. For $q<1$,
$$
             \mathbb E U_i(Z)
             =\frac{\mathbb E[(Z_i-qx_i) f(Z)]}{1-q^2}.
$$
The centered coordinate functions divided by $\sqrt{1-q^2}$ are
orthonormal. Bessel and Cauchy–Schwarz give (4) by integrating
$(1-q^2)^{-1/2}$.

Choose $b$ maximizing $I_b(f)$ and put
$C=C(f)$, $I'=\sum_{i\ne b} I_i(f)$. Since oddness implies that
all nonlinear Walsh terms have degree at least three,
$$
    1-C/2\le\sum_i \widehat f(\{i\})^2
            \le\sum_i I_i(f)^2\le I_b(f) I(f).
$$
Here $I(f)=\sum_A |A|\widehat f(A)^2\ge1$ and
$\widehat f(\{i\})=\mathbb E U_i$. In particular
$$
      1-I_b(f)\le 3C/2,\qquad I'\le 5C/2,\qquad
      I(F)\le4C\quad\text{for } F(x)=x_b f(x).                  \tag{5}
$$
Multiplication by $x_b$ reverses the change event in direction $b$
and leaves all other events fixed. Separating this coordinate keeps
every error proportional to $C$, including arbitrarily close to a
signed coordinate.

## Paying for variation within the face

For any sign $F$, the unconditioned coupling satisfies
$$
     \Pr[F(X)\ne F(Y)]
        =\tfrac12\sum_A(1-p^{|A|})\widehat F(A)^2
        \le\eta I(F)/2.                                         \tag{6}
$$
In direction $b$, centering and independence of $U_b$ from bit $b$
give
$$
       \mathbb E_b[U_b(X)V_b]
          \le\mathbb E_b|U_b(X)-U_b(Y)|\le\eta I'.
$$
For the last bound hold bit $b$ fixed in (6) and use the two values
of that bit in the half-difference defining $U_b$.

For $i\ne b$, use $|g_i|\le1$ to obtain
$$
      U_iV_i\le |U_i|-g_iU_i+|g_i|U_i V_i
$$
at $X$. In the last term subtract $|g_i(Y)|U_i(Y)$ from its
coefficient, at no cost by centering. When $U_i(X)=U_i(Y)$,
use $|U_i(X)|\,|g_i(X)-g_i(Y)|$. Otherwise bound the difference by
the two absolute terms. Switching from $\mathbb E_i$ to the
unconditioned coupling in these nonnegative bounds costs at most
a factor $1/p$. Symmetry of $X,Y$ then bounds the sum in (3) by
$$
                   C+\eta I'+(A+2B)/p,                            \tag{7}
$$
where
$$
 \begin{aligned}
 A&=\sum_{i\ne b}\mathbb E |U_i(X)|\,|g_i(X)-g_i(Y)|,\\
 B&=\sum_{i\ne b}\mathbb E
       |U_i(X)|\,|g_i(X)|\mathbf1_{U_i(X)\ne U_i(Y)} .
 \end{aligned}
$$
Here the unused $b$ contribution to $C$ is nonnegative.
Cauchy–Schwarz gives $A\le\sqrt{I'\eta C}$, since
$$
    \sum_i\mathbb E |g_i(X)-g_i(Y)|^2
      =2\sum_{D\ne\varnothing}\frac{1-p^{|D|-1}}{|D|}
                                   \widehat f(D)^2
      \le 2\eta\sum_{|D|\ge3}\widehat f(D)^2\le\eta C.
$$

For $B$, use $F=x_b f$ from (5). A change of $U_i$ for $i\ne b$
requires a change of $X_b$ to $Y_b$, a change of $F$ from $X$ to $Y$,
or a change of $F$ from $X^i$ to $Y^i$. The first event has probability
$\eta/2$ even conditional on $X$. The other two have equal weighted
contributions since $U_i,g_i$ do not use bit $i$ and the joint law
is unchanged by flipping it at both ends. Put
$s'(X)=\sum_{i\ne b}|U_i(X)|$. Apply (4) only on these active
directions and use (6) to get
$$
 \begin{aligned}
    B&\le \eta I'/2+
       \pi\mathbb E[\mathbf1_{F(X)\ne F(Y)}\sqrt{s'(X)}]\\
     &\le \eta I'/2+\pi\sqrt{\eta I(F) I'/2}
      \le \eta I'/2+\pi\sqrt{5\eta}\,C .
 \end{aligned}
$$
In (7) the total excess over $C$ is at most
$$
       p^{-1}\big(5\eta+(\sqrt{5/2}+2\pi\sqrt5)\sqrt\eta\big) C
                           \le \epsilon C.
$$
This proves (3) and completes the argument.
