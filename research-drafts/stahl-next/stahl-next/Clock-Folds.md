# Common clocks preserve antipodes through a fold

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Fractional folds](Fractional-Folds.md#the-contraction) · [Local fitting](Local-Transfers.md#the-local-estimate)

## The coupled contraction

Take a cube, possibly times another graph $G$. A state $x$ has
cube neighbors $x^i$ and transverse neighbors obtained by steps
in $G$. Let $F$ be a list of bits and let $e$ be another list
of bits called errors, partitioned among the cube directions.
Use Hamming distance $D$, put $D_e(x,y)=D(e(x),e(y))$, and
let $t_i(x)$ count the errors in direction $i$ that change
on $x,x^i$. Suppose
$$
 \begin{aligned}
 D(F(x),F(x^i))&\le1+2t_i(x)-D_e(x,x^i),\\
 D(F(x),F(y))&\le b-D_e(x,y)\qquad(xy\text{ transverse}).
 \end{aligned}                                                  \tag{1}
$$
Here $b\ge0$ is arbitrary, and all lists and graphs are finite.

There is a single random map $\pi$ of the states, preserving
the $G$ coordinate, for which $A(x)=F(\pi(x))$ satisfies
$$
 \begin{aligned}
   \mathbb E D(A(x),A(x^i))&\le1,\\
   \mathbb E D(A(x),A(y))&\le b\qquad(xy\text{ transverse}),\\
   \mathbb E D(A(x),F(x))&\le |e(x)| .
 \end{aligned}                                                  \tag{2}
$$
Every state with zero errors stays fixed. Every involution
commuting with the cube flips and preserving each error bit
commutes with $\pi$ **for every realization**. In particular
when all errors are even and all outputs opposite at antipodes,
each random output list is itself opposite at antipodes, with
its full length. The edge bounds are on expected Hamming
distances for a common random list, which is stronger than a
bound on the distance between its coordinate means.

## Construction and proof

Use one clock of rate one for every error bit and one stopping
clock of rate one, all independent Poisson processes. Run all
states with these same clocks. When an error's clock rings, a
state flips the direction owning that error if the error is
currently one, and stays still otherwise. Stop all trajectories
at the first stopping ring and use the resulting states as
$\pi$. Equivalently draw uniformly from the error names and a
stop symbol at each step. Each finite word gives the asserted
symmetry and the assertion about zero errors.

For the proof first use stopping rate $a>1$. Write $d(x,y)$
for the expected final Hamming distance, a pseudometric, and
$L$ for its maximum on cube edges. On an edge $y=x^i$
attaining the maximum put $t=t_i(x)$ and $h=D_e(x,y)-t$.
At a clock moving both states the two new states still form
a cube edge. Of the clocks moving just one, the $t$ in
direction $i$ coalesce the states and the $h$ others give
a pair at cube distance two. Condition on the first clock,
using the same future random word at all states. The triangle
inequality bounds the last distances by $2L$, so after
canceling the clocks moving both or neither,
$$
                 (a+t-h)L\le a D(F(x),F(y))\le a(1+t-h).
$$
The factor on the left is positive by (1), hence $L\le a$.
Let $a$ decrease to one. The law of the word converges in
total variation, for instance by truncating the geometric
tail, so at rate one $L\le1$.

Now take a transverse edge maximizing $d$ among transverse
edges, with value $B$. When both states move, their new pair
is still transverse. When just one moves, use a transverse
edge and a cube edge. The same conditioning at rate one gives
$$
                B\le D(F(x),F(y))+D_e(x,y)L\le b.
$$
Finally, writing $R(x)=\mathbb E D(A(x),F(x))$, condition on
the first ring among stopping and the $|e(x)|$ active clocks.
For an active clock of direction $i$ the conditional distance
is at most $d(x^i,x)+R(x)$ by coupling the future word to
one starting anew at $x$. Hence
$(1+|e(x)|)R(x)\le |e(x)|(1+R(x))$, proving (2).

## The antipodal matching application

Start with a palette on the $n$-sets of $2n$ points with at
most $2s+1$ changes per exchange. Choose **any partial
matching** of $r$ pairs. Consider all sets taking one from
each pair and any $n-r$ of the remaining points. This is
the product of the $r$-cube with the remaining middle
Johnson layer.

Designate $s$ disjoint names per matched point, and compare
each to either orientation of its point bit. Use the
resulting errors in that point's direction. Keep every other
name in $F$. On a cube edge the moving designations change
$2s-t_i$ times, the other designations $D_e-t_i$ times.
On a transverse exchange the designations change $D_e$
times. Thus (1) holds with $b=2s+1$.

If all original names are opposite at complements then
the errors are even, so the coupling preserves the full
complement rule. For a complete matching this gives a
single random binary list of length $N-2ns$ opposite at
every pair of opposite corners, with expected edge cost at
most one on **every** edge. For a partial matching the same
rule holds across complementary transverse slices, and
all transverse edges still cost at most $2s+1$ in expectation.
The orientation choices can preserve any prescribed set of
states on which every designated name differs from its point
bit by a fixed bit.

## A version with an endpoint loss

Return to (1) and let $x\mapsto\bar x$ be any involution
commuting with the flips. Suppose
$$
          D(F(x),F(\bar x))\ge \Delta+D_e(x,\bar x)-g(x)
$$
for a nonnegative $g$. The errors need not be even.
At rate one,
$$
                 d(x,\bar x)\ge\Delta-\mathbb E g(\pi_0(x)),
                                                                    \tag{3}
$$
where $\pi_0$ uses the same construction with activation bits
$e_c(x)e_c(\bar x)$ in place of $e_c(x)$. In particular a
uniform bound on $g$ is preserved.

Indeed put $h(x)=\Delta-d(x,\bar x)$. For a clock moving
only one state, the new pair has expected distance at least
$d(x,\bar x)-1$ by (2). For a clock moving both the new
pair is exactly $x^i,\overline{x^i}$. If $m_i(x)$ is the
number of such clocks in direction $i$, conditioning gives
$$
        h(x)+\sum_i m_i(x)\big(h(x)-h(x^i)\big)\le g(x).
$$
The corresponding equality has solution
$\mathbb E g(\pi_0(x))$ by first-clock conditioning.
The maximum principle gives (3). The terminal distribution
need not preserve the uniform law, so (3) does not on its
own transfer an average loss unchanged.

The construction gives a common probability space on the
entire product chosen above. Different matchings can give
different random maps. The expected edge bound alone also
allows the identity on a cube, so an excess bound requires
further information beyond (2).
