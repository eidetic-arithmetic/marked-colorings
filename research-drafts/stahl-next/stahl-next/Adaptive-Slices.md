# Adaptive restrictions and moments of the designated error count

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Suppose $N=2ms+\Delta$ labels on the middle layer of $2m$ points
are opposite at complements, with edge Hamming distance at most
$2s+1$, where $\Delta\ge0$ and $s$ is a nonnegative integer.
Fix any $0<\delta\le1/4$. Constants below may depend on $\delta$.
There is a restriction to the middle layer on $2n$ points,
$n=m-O(m^{1/2+\delta})$, with $s$ disjoint designated labels per
remaining point and remaining list $F$, satisfying
$$
    D_F(z,-z)\ \ge\ \Delta+D_e(z,-z)-g(z),\qquad
               \mathbb E g=O(m^{1/4+5\delta/8}).                        \tag{1}
$$
Here $e$ denotes the binary designated errors against the
corresponding signed point indicators, $-z$ is the opposite
free half, and $g\ge0$. Write $U(z)=|e(z)|$. On the **same**
restriction, for every fixed $q\ge1$,
$$
           \|U\|_q\ll_q\sqrt{n/\log n}.                        \tag{2}
$$
For a uniform free transversal of a uniform matching,
the **unclipped** sum $B$ of the numbers of changes of $F$
on directions with any moving error change satisfies
$$
                         \|B\|_2\ll\sqrt{n/\log n}.              \tag{3}
$$
Together these ensure that the scale of the
[sharp first moments](Switching-Owners.md#sharpness-of-three-estimates)
persists even after conditioning on moderately rare events by
Hölder. For example the expected number of pairs of bad
incidences is $O(n/\log n)$.

The operations are to transfer the surplus in (1) through
successive paid restrictions, and to sample the sphere
coupling at the distance of two balanced projections of
correlated sign vectors. This supplies a hypercontractive
averaging operator on the middle layer with a small expected
path cost from most starting points.

## Successive restrictions

More generally suppose on any current middle layer we have
(1) with some nonnegative loss $g$. Move **any** further $2t$
points into the paid ground and fix their half $\beta$. Adjoin
their $2ts$ designated labels to $F$ to get $F'$, leaving
the errors $e'$ at the points still free. For
$$
          X=(\beta,z),\quad Y=(-\beta,-z),\quad Z=(\beta,-z)
$$
one has
$$
 \begin{split}
   D_{F'}(X,Y)&\ge\Delta+2ts+D_{e'}(X,Y)-g(X),\\
   D_{F'}(Y,Z)&\le 2ts+g_1-D_{e'}(Y,Z).
 \end{split}
$$
The first inequality adds the newly paid labels, whose
contribution is exactly $2ts$ minus their error distance.
In the second use the minimum parity cost $g_1$ along a
shortest path on the new paid points. The other designated
point signs are unchanged on this path's endpoints.
Consequently
$$
       D_{F'}(X,Z)\ge\Delta+D_{e'}(X,Z)-g(X)-g_1 .              \tag{4}
$$
On averaging over the new paid half and the new free half the
new cost has mean $O(\sqrt t)$ by
[the sphere coupling](Sphere-Coupling.md#the-square-root-range),
for each fixed choice of the new paid ground.
We need no complement symmetry of the labels on the current
slice. This permits the new ground to depend on all previous
choices. One may also change the signs of any designated
comparisons, since their error distances do not change.

### Finding a slice with few inaccurate designations

We use the following quantitative version of
[balanced padding](Paid-Slices.md#balancing-without-a-large-density-change).
On $2u$ points fix $b$ points to be included in a uniform
$2t$-set, and take a uniform half of this set and a uniform
half of its complement. If $b\le t$ and $t\le u/2$, the union
has density at most $1+C b/t$ relative to the uniform layer.
Indeed for $b=0$ this is exact. For $b\ge1$ the ratio is
largest at the most balanced pattern on the fixed points by
the binomial ratios in that proof. There Stirling gives at
most
$$
     \left(\frac{2t}{2t-b}\right)^{1/2}
     \left(\frac{2u-b}{2u}\right)^{1/2}(1+O(1/t)),
$$
as claimed.

Initially give every label its closest signed point. By the
[owner count](Concentrated-Owners.md#counting-excess-owners),
only $O(\sqrt m)$ points have count different from $s$.
Take them into a first paid ground with half-size
$t_0=O(\sqrt m+1)$ at least their number, using balanced
padding. For each of the remaining points designate all its
$s$ labels. The argument for (4) in
[the correction proof](Correcting-Owners.md#why-complementation-survives-the-correction)
gives (1) on the resulting slice with mean loss $O(\sqrt{t_0})$
on average over this choice. By the density bound and
[the full error estimate](Concentrated-Owners.md#the-reduction)
the remaining total mean error is $O(\sqrt m)$ on average.

Set $R=\lceil m^{\delta/4}\rceil$ and $\eta=m^{-\delta/8}$.
At each of $R$ further stages, count the designated labels
with current error probability greater than $\eta$. Write
$H$ for their number. If $H\le m^{1/2-\delta/16}$, stop successfully.
Otherwise choose all $b$ points owning such labels, and seek to
move them into a new paid ground by balanced padding with
$t=Rb$. Stop unsuccessfully if this would make the cumulative
sum of the new half-sizes exceed $m^{1/2+\delta}$. If neither stop
applies, make the move. Running out of stages without stopping
successfully also counts as failure.

Here are the bounds for this experiment. Keep the state fixed
after stopping. At an actual move, conditional on the present
choices, if $Q$ is the current mean total error, the next
mean total error has conditional expectation at most
$$
                      (1+C/R)(Q-H\eta)
$$
by removing the listed labels and applying the density estimate.
Thus by dividing by successive powers of $1+C/R$ and summing,
$$
              \mathbb E\sum_{\rm moves} H=O(\sqrt m/\eta).
$$
The same bound holds including the attempted final move when
stopping because of the size budget. Indeed at such a stop
one can set the remaining error budget to zero for this
calculation, since $Q\ge H\eta$. Therefore the probability of
exceeding the size budget is at most
$O(R\sqrt m/(\eta m^{1/2+\delta}))=o(1)$ as $b\le H$. Exhaustion
costs at most $O(\sqrt m/(\eta R m^{1/2-\delta/16}))=o(1)$.

By (4), at each move the old mean loss is multiplied in expectation
by at most the density factor $1+C/R$, and the new contribution
is $O(\sqrt t)$. Since
$\sum_{\rm moves}\sqrt t\le \sqrt{R m^{1/2+\delta}}=O(m^{1/4+5\delta/8})$,
the final expected mean loss is $O(m^{1/4+5\delta/8})$. The expected mean error of the true stopped process
is $O(\sqrt m)$ by the same density factors without the
artificial deletion at failure. Thus there exists a successful
choice giving (1), with
$$
     \mathbb E U=O(\sqrt n),\qquad
     \#\{c:\Pr(e_c=1)>\eta\}\le m^{1/2-\delta/16}.                 \tag{5}
$$
The remainder uses only (5) and the Hamming bound on this
fixed slice. All moments will be estimated on it.

## Two sampling facts

For a uniform $X$ on the middle layer of $2n$ points sample
$Y$ uniformly at distance $k$. Write $g_k(X,Y)$ for the
least parity cost on a shortest path. For $q\ge2$ we have
$$
     \left\|\mathbb E[g_k(X,Y)\mid X]\right\|_q
                         \lesssim \sqrt{qk}.                    \tag{6}
$$
Indeed in [the consecutive sphere coupling](Sphere-Coupling.md#the-sphere-inequality)
the conditional expected number of changes at step $j$ is the
mean over its row of the absolute difference of the two color
frequencies there. After also averaging $X$, conditional on the
row, the first side is a uniform $j$-subset of the $n+1$
extensions. By the hypergeometric exponential tail bound
for the color proportion in the smaller side, the $L^q$
norm of the difference of proportions is
$O(\sqrt{q/\min(j,n+1-j)})$. Indeed the difference is at most
twice the deviation of that smaller proportion from the full
row proportion. Sum by conditional Jensen and Minkowski up to
$k$, using the uniform law at each sphere in that coupling.
This gives (6). Here the norm controls conditional expected cost. No moment
bound for the cost of individual paths is needed.

For $0<p\le1/4$ take a uniform sign vector in $2n$ coordinates
and a second one formed by independent flips with probability
$p$. Project each independently to a uniformly random nearest
balanced vector. Use their positive sets as $X,Y$, and write
$P_p$ for conditional averaging from $X$ to $Y$. Both marginals
are uniform. The coupling is reversible and invariant under all
point permutations. Conditional on the distance $k$ it gives
the uniform distance-$k$ coupling. Put $\theta=\mathbb E k/n$.
Then
$$
      \theta\le p+O(n^{-1/2}),\qquad
       \Pr(i\in X\triangle Y\mid X)=\theta\quad\text{for all }i.
$$
The first estimate counts the raw flips plus the two balancing
distances of mean $O(\sqrt n)$, remembering that the set
difference in both directions has size $2k$. The second follows
by symmetry on each half. In particular for $p\ge n^{-1/2}$,
the conditional mean cost $G(X)=\mathbb E[g_k(X,Y)\mid X]$
has
$$
                      \|G\|_q\lesssim\sqrt{qnp}                 \tag{7}
$$
by (6) and Jensen.

For $q>1$ this coupling satisfies
$$
       \|P_p v\|_q\le
       \|v\|_{1+(q-1)(1-2p)^2}.                                 \tag{8}
$$
Indeed the operator is the composition of conditional averaging
to the sign cube, ordinary cube noise of correlation $1-2p$,
and conditional averaging back. Apply the Bonami–Beckner
inequality to the middle operator and Jensen to the other two.
Applying cube noise of correlation $\sqrt{1-2p}$ twice gives
for an event of measure $a$ on the layer
$$
          \Pr(X,Y\text{ both in the event})\le a^{1/(1-p)}.     \tag{9}
$$
Here one takes the squared second norm after the first half of
the noise and uses input exponent $2-2p$.

## Incoming errors and tails

For this coupling put $V=|\operatorname{supp}e(X)\cap
\operatorname{supp}e(Y)|$, and let $T_X,T_Y$ count the errors
at the respective endpoints whose owners move, that is, lie
in $X\triangle Y$. Then
$$
             U(X)\le V+g_k(X,Y)+2T_X+T_Y.                    \tag{10}
$$
In fact the designated distance equals
$2sk+D_e(X,Y)-2t'$, with $t'$ the number of moving designations
whose errors change. The distance is at most $2sk+g_k$.
Split $D_e$ into lost and gained errors. Moving losses are
at most $T_X$, moving gains at most $T_Y$. Hence all losses
number at most $g_k+2T_X+T_Y$ after subtracting the gains.
This proves (10).

Averaging given $X$ yields
$$
      (1-2\theta)U\le G+\mathbb E[V\mid X]+\mathbb E[T_Y\mid X].
                                                                  \tag{11}
$$
In particular (9),(5) give
$$
                 \mathbb E V\le \eta^p\mathbb E U+m^{1/2-\delta/16}.
                                                                  \tag{12}
$$
Take $p=C_0/\log n$ with a sufficiently large $C_0=C_0(\delta)$ so
that $\eta^p\le1/4$. Since $\mathbb E T_Y=\theta\mathbb E U$,
(7),(11),(12) prove
$$
                     \mathbb E U\lesssim\sqrt{n/\log n}.        \tag{13}
$$
We will also use the coarser bound $\|U\|_a\ll_a\sqrt n$ for
every fixed $a\ge2$. For this take $p=1/8$ and use $V,T_Y\le U(Y)$
in (11). By (7),(8) this gives
$$
        \|U\|_a\lesssim_a \sqrt n+\|U\|_{1+(a-1)(3/4)^2}.
$$
Interpolate the last norm between the first and the $a$th
using (5). The exponent of $\|U\|_a$ on the right is strictly
less than one, giving the coarse bound.

Fix $a\ge2$. Let $U^*$ be the nonincreasing rearrangement of
$U$ on $[0,1]$ and write
$$
       M(\alpha)=\alpha^{-1}\int_0^\alpha U^*(u)\,du,\qquad
       D=\sup_{0<\alpha\le1}\alpha^{1/a}M(\alpha).
$$
Equivalently $M(\alpha)$ is the maximum of
$\alpha^{-1}\mathbb E[fU]$ over $0\le f\le1$ of mean $\alpha$.
For such a function $f$,
$$
 \begin{aligned}
  \mathbb E[f(X) T_Y]
    &\le \mathbb E[U(Y)\min(\theta,(P_pf)(Y))]\\
    &\le D\,\alpha^{1-1/a}\theta^{1/a}.                       \tag{14}
 \end{aligned}
$$
Indeed for each designation given $Y$ the expected weight of
$f(X)$ with its owner moving is at most $\theta$ and at most
$(P_p f)(Y)$. The resulting weight divided by $\theta$ is at
most one with mean at most $\alpha/\theta$. The definition
of $D$ gives (14), also when $\alpha/\theta>1$.

For a sufficiently small constant $\kappa_a>0$ first take
$\alpha\ge n^{-\kappa_a}$. Choose
$$
          p=C_1\frac{\log(e/\alpha)}{\log n}
$$
with $C_1=C_1(\delta)$ large enough that $\eta^p\le\alpha$.
Take $\kappa_a<\delta/16$ small enough that
$2\theta+\theta^{1/a}\le1/2$ uniformly here for all sufficiently
large $n$. For the maximizing $f$ use (11) times $f(X)$.
By (7) with $q=2\log(e/\alpha)$ and Hölder,
$$
          \alpha^{-1}\mathbb E[fG]
             \lesssim\sqrt{n/\log n}\,\log(e/\alpha).
$$
The overlap term divided by $\alpha$ is $O(\sqrt{n/\log n})$
by (12),(13) and the strict choice $\kappa_a<\delta/16$. Using (14)
as well gives
$$
      (1-2\theta)\alpha^{1/a}M(\alpha)
          \le C_a\sqrt{n/\log n}+\theta^{1/a} D .
$$
We used $\sup_{\alpha\le1}\alpha^{1/a}\log(e/\alpha)<\infty$.
For $\alpha<n^{-\kappa_a}$ the coarse bound at exponent $2a$
gives $\alpha^{1/a}M(\alpha)\le\alpha^{1/(2a)}\|U\|_{2a}
=o(\sqrt{n/\log n})$. Taking the supremum and absorbing proves
$D\ll_a\sqrt{n/\log n}$. Since $U^*(u)\le D u^{-1/a}$,
integration at any fixed $q<a$ proves (2).

## The second moment on moving directions

Fix a matching. Use $u_i(x)$ for the number of errors at the
two owners of pair $i$, **without truncation**. Put
$B_{\rm in}(x)=\sum_i u_i(x^i)$, so $U=\sum_i u_i$.
The [commuting projection identity](Free-Squares.md#incoming-and-outgoing-errors)
gives
$$
      \mathbb E_x(B_{\rm in}-U)^2
        =4\sum_{i,j}\langle D_j u_i,D_i u_j\rangle,\qquad
      D_j v=(v-v\circ\operatorname{flip}_j)/2 .
$$
At a corner let $t_j$ be the number of moving errors changing on
edge $j$. We have $\sum_i 2|D_j u_i|\le1+2t_j$ by the edge
bound. Call $j$ bad if $t_j>0$.

* For two bad directions use twice the absolute product bounded
  by the sum of the squares. The resulting total is
  $O(\sum_{j\ {\rm bad}} t_j^2)$ by the last column estimate.
  The expected value is $O(\mathbb E U^2)$ since
  $t_j\le u_j(x)+u_j(x^j)$ and
  $\sum_j u_j^2\le U^2$.
* For one bad and one good direction the factor from the good
  direction is bounded by one. Sum the other column, giving
  $O(\sum_{j\ {\rm bad}}t_j)$, also covered.
* For two good directions use the mutual pair count in
  [the same proof](Free-Squares.md#incoming-and-outgoing-errors),
  of expectation $O(1)$ over matching and corner. This count
  concerns only changes of error status and does not depend
  on truncation.

Thus $\mathbb E B_{\rm in}^2\lesssim1+\mathbb E U^2$.
Since $B\le2(U+B_{\rm in})$, (2) proves (3).
