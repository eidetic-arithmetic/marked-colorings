# A common concentration measure for the corrected palette

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Simultaneous tests](Many-Tests.md) · [Graphs of corrected values](Palette-Flows.md)

## Expansion away from antipodes

On a fixed matching cube of dimension $n$ use
[the hypotheses and notation for simultaneous tests](Many-Tests.md#a-logarithmic-dependence-on-the-number-of-tests).
Let $\mu_0$ be the uniform law pushed to the corrected
values $Y=(f-g)/2$, using the sum distance there. Put
$$
          T=\log(2+\min(n,s))
                         \big(1+(nJ)^{1/4}+\sqrt J\big).
$$
Take
$$
             C T\log(2n)\le r\le\sqrt n                        \tag{1}
$$
for a sufficiently large absolute $C$. There is a symmetric
probability measure $\mu$ on the corrected values with
$$
             \mu\le C'\frac{\sqrt n}{r}\mu_0
$$
such that, **simultaneously for all sets** $A$ at distance
at least $2r$ from $-A$,
$$
                   \boxed{\mu(A)\le
                   e^{-c r/T}\mu_0(N_r(A)).}                   \tag{2}
$$
Here $N_r$ is the open $r$-neighborhood and $c,C'>0$
are absolute. For example the same measure has
$\mu\{Z\ge r\}\le e^{-c r/T}$ for every odd real
$1$-Lipschitz reading $Z$. Also, for every ball of radius $a$
centered at a point of norm at least $a+r$, its $\mu$-mass
is at most $e^{-c r/T}$ times the $\mu_0$-mass of the ball
with the same center and radius $a+r$.

One can instead take the intrinsic distance in either
[graph of corrected values](Palette-Flows.md#intrinsic-paths),
with each edge given the sum distance of its two corrected
values. In this case take $\mu_0$ on the vertices of that
graph, and $-A$ under the induced involution. On the graph
with just the local identifications, every square with
four clean edges traces stays and immediate reversals
after projection. Indeed at the middle of any two-step
reversal of the corrected walk, the preceding and following
corners are identified by the rule defining the graph.
Thus the hypotheses on the readings remain valid. In
both graphs one can use any lengths at most $1+2a_i$
for each occurrence of an edge, invariant under the
involution, and the distance assertion (2) still applies.

For $N=2ns+\Delta$ labels, $r\le\Delta/4$ and the sum
distance, (2) applies to every subset of diameter at most
$\Delta/2$. Indeed $\|Y\|_1\ge\Delta/2$, so for any
two such values $y,z$ in that subset,
$\|y+z\|_1\ge2\|y\|_1-\|y-z\|_1\ge2r$.
Consequently if a family of those subsets has disjoint
$r$-neighborhoods, its union has $\mu$-mass at most
$e^{-c r/T}$ irrespective of the size of the family.

## Paying only for the mean number of active tests

Here is the improvement to the
[many-test inequality](Many-Tests.md#a-logarithmic-dependence-on-the-number-of-tests)
used in (2). Take any finite list of odd $1$-Lipschitz
readings $Z_j$, and set
$$
 m(x)=\#\{j:Z_j(x)\ne0\},\qquad
                     L=\log(2n+\mathbb E m).
$$
Use the same notation $p=\Pr\{\max_j|Z_j|<r\}$, taking
the maximum of the empty list to be zero. For $8\le r\le\sqrt n$,
$$
      1\ll \frac{\sqrt n}{r}\,p+\frac{LT}r+
                                \left(\frac{LT}r\right)^2.     \tag{3}
$$
The total number of tests does not enter. This also holds
with an independent random choice of the whole list,
including any repetitions. Average over that choice in
both $p$ and $\mathbb E m$.

For the proof put $D=\lceil n^4(1+\mathbb E m)\rceil$.
Use the same [random scores](Many-Tests.md#random-scores)
as before, with rate $\lambda=8\log(2D)/r=O(L/r)$.
Condition the exponentials **individually** to be at most
$r/4$. Their joint law on any prescribed sublist of size
at most $D$ thus coincides with that of independent
exponentials conditioned on a single event of probability
at least $3/4$. The dummy score $T_0$ remains uniform
on $[r/2,3r/4]$.

At a corner with $m(x)\le D$, all indices outside the
nonzero sublist have score at most $r/4$. They cannot
win or come within strictly less than $r/4$ of the top
score. Consequently when the first gap must be at most
$2h$ and $h<r/8$, one can use the first gap estimate
(2) there on the nonzero sublist alone. For $h\ge r/8$
the bound $O(\lambda h)$ is automatic.

Likewise in the [square estimate](Many-Tests.md#two-nearby-gaps-on-a-square),
for $d<r/16$ the top three scores are within $4d<r/4$,
so the two gap estimate uses just the nonzero sublist.
For $d\ge r/16$ the estimate $O(\lambda^2 dh)$ follows
from the first gap estimate or the trivial estimate as
in that proof. These arguments only use the sublist at
the charged corner. Its membership is fixed before the
scores are drawn. The clean zero-edge test against $T_0$
also works unchanged.

The remaining corners have probability at most $n^{-4}$.
Use the direct bounds $O(\sqrt n)$ for the edge error norm
and $O(n)$ for the assigned square norm there. Their
contribution is $O(n^{-3})$, which can be absorbed for
large $n$. For bounded $n$ increase the implicit constant
in (3). The same dyadic summation and winding argument as
in [the simultaneous estimate](Many-Tests.md#winding)
give (3), since $\log(2+\min(r,s))$ bounds the cost per
dyadic summation up to an absolute factor.

## A fractional cover and its dual

Take nonnegative weights $w_A$ on sets with
$\operatorname{dist}(A,-A)\ge2r$, discarding the empty
set, and put
$$
         M=\sum_A w_A\mu_0(N_r(A)),\qquad
                     h(y)=\sum_{A\ni y} w_A.
$$
We claim that for $\eta=\exp(-c r/T)$ and $c$ sufficiently
small, under (1) one has
$$
          M\le1/\eta\quad\Longrightarrow\quad
          \mu_0\{h<1\}\ge c_0 r/\sqrt n                         \tag{4}
$$
for an absolute $c_0>0$.

For each $A$ use the odd test
$$
           Z_A(y)=(r-d(y,A))_+-(r-d(y,-A))_+ .
$$
It is $1$-Lipschitz. Indeed the open neighborhoods are
disjoint, and between opposite neighborhoods the sum of
the two magnitudes is at most the distance by the
$2r$ separation. The value on $A$ is $r$. Use independently
a Poisson number of copies of each test with mean
$4\log(2n)w_A$. Thus $\mathbb E m\le 8\log(2n) M$ by
symmetry, and
$$
        p\le\mu_0\{h<1\}+(2n)^{-4}.
$$
In (3) we now have $L\le C_1\log(2n)+c r/T$. Choose $c$
small and the constant in (1) large, so the last two
terms of (3) and the contribution of $(2n)^{-4}$ are
absorbed. This proves (4).

Finally consider all probability measures $\nu$ bounded by
$(2\sqrt n/(c_0 r))\mu_0$. If none satisfies the simultaneous
bounds $\nu(A)\le\eta\mu_0(N_r(A))$, finite-dimensional
separation gives nonnegative weights $w_A$ with
$$
                      \int h\,d\nu>\eta M
$$
for every such $\nu$. Indeed the compact convex set of
vectors $(\nu(A)-\eta\mu_0(N_r(A)))_A$ would miss the closed
negative orthant. Every nonempty set has positive neighborhood
mass since the vertex set is the support of $\mu_0$.
Rescale the weights so that $\eta M=1$. By (4) the
conditional law of $\mu_0$ on $\{h<1\}$ is admissible,
a contradiction. Average a feasible measure with its
reflection to get the required symmetric one.
