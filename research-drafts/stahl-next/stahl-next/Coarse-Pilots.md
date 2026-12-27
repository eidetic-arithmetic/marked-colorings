# Coarsening pilot advice without losing prediction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Pilot transfers](Pilot-Transfers.md) · [Coding on advice cells](Advice-Cells.md)

## Agreement on matched input bits

Take a uniform bit vector $X$ on a block of $d$ directions.
The target at direction $i$ is any bit $z_i(X)$. There need
not be any independence of the targets. Choose a Bernoulli
sample $S$ of the directions with probability $p>0$. Let
$G=G_S(X)$ be arbitrary finite advice. The decoder has $S$,
the pilot input bits $X_S$ and $G$. Write
$$
             H=H(G\mid S,X_S).
$$
Let $X'$ be an independent copy conditionally on these decoder
data, and put
$$
     R=\mathbb E\sum_{i\in S}[z_i(X)\ne z_i(X')] .
$$
Then
$$
 \boxed{\mathbb E\sum_{i:X_i=X'_i} [z_i(X)\ne z_i(X')]
                      \le \frac{H+R}{(1-e^{-1})p}.}             \tag{1}
$$
There may also be exterior data known throughout, with the
block uniform and the pilot sampling independent conditionally
on that exterior. No stability of the advice when adding or
deleting a pilot is needed.

For the proof, compare the prescribed law to a reference law
keeping $X,S$ but resampling $X'$ uniformly given just $S,X_S$.
The relative entropy is $H$. Under the reference law,
conditionally on $X,X'$, each index with $X_i=X'_i$ is in
$S$ independently with probability $2p/(1+p)$; no other
indices occur. Indeed a sampled bit is copied and an unsampled
bit has an independent fair copy. Write $D$ for the sum on
the left in (1), without expectation, and $D_S$ for the sum
defining $R$. Under the reference law,
$$
   \mathbb E\left[\exp((1-e^{-1})pD-D_S)\mid X,X'\right]
     = e^{(1-e^{-1})pD}
          \big(1-(1-e^{-1})2p/(1+p)\big)^D\le1 .
$$
The relative entropy bound on an exponential moment gives
(1), by Jensen on dividing the exponential by the density
ratio under the prescribed law.

For example $R\le2D_0$ if the decoder can reconstruct the
pilot targets at mean Hamming error $D_0$. More generally
in (1) one can replace $H$ by
$I(X;X'\mid S,X_S)$ for any coupling copying the pilot bits
with both marginals conditionally uniform given $S,X_S$.
The same proof works for individual targets with any finite
range and for vectors of targets counted by whether the
whole vector differs.

## Selecting directions

From the decoder data choose $I\supseteq S$ by including
each remaining $i$ if either possible value of $X_i$ gives
conditional probability at least $1/2$ of $z_i=1$. Ignore
impossible values. Then
$$
   \mathbb E|I\setminus S|\ll
              \mathbb E\sum_i z_i +H,\qquad
   \mathbb E\sum_{i\notin I} z_i \ll (H+R)/p .                 \tag{2}
$$
Indeed the expected number of unsampled indices with either
posterior input-bit probability below $1/4$ is $O(H)$ by
the information sum in [the pilot argument](Pilot-Selectors.md#from-information-to-a-selector).
Off these exceptions a selected index has posterior
probability at least $1/8$ of $z_i=1$. On an unselected
index and given $X$ with $z_i(X)=1$, the conditional
probability of $X'_i=X_i$ and $z_i(X')=0$ is at least
$1/8$. This proves (2) by (1).

For flipped-end errors $z_i(X^i)$, the same missed-count
bound holds with the additional cost
$$
       \mathbb E\#\{i\notin S:
               z_i(X^i)\ne z_i(X),\ G_S(X^i)\ne G_S(X)\}.       \tag{3}
$$
In fact if $G$ is unchanged then selection is unchanged,
and one can use uniformity after the flip. If the target
is unchanged use the starting count. Thus even a large
boundary of the advice need only be paid in (3) where it
changes simultaneously with the corresponding target.

## Reducing the boundary for transfer-free pilots

In the [pilot transfer setting](Pilot-Transfers.md#the-transfer-parameter)
assume $V=0$ identically. Thus no step missing a moving
change ever changes a nonmoving designation. Extra labels
are unrestricted except by the original step bound.
For clarity take a single designation index per direction,
as in that proof. There are $k$ blocks and the current
block uses pilots with probability $p=u k^{3/2}/\sqrt n$,
$1\le u\le \sqrt n/k^{3/2}$. For any $1\le r\le u$ one
can choose the advice with
$$
 \begin{aligned}
     H&\ll (u^{2/3}+r)\log(2n),\qquad R\le4r,\\
     \mathbb E\sqrt{\#\{j\in B\setminus S:
                      G_S(X^j)\ne G_S(X)\}}
                        &\ll u/r .
 \end{aligned}                                                    \tag{4}
$$
The expectation includes matching, partition, pilots and
any public randomness of the advice, the latter also supplied
as exterior data. Given the pilots, that randomness can be
drawn independently of $X$; in (1) one may equivalently give
independent random seeds for every possible pilot list in
advance. The simultaneous charge (3) is zero. In particular
take $r=u^{2/3}$. The missed mass stays at most
$O(\sqrt n\log(2n)/(k^{3/2}u^{1/3}))$, while the boundary
bound is reduced from $O(u)$ to $O(u^{1/3})$.

Indeed, given the exterior and pilot input bits, each step
changes at most one pilot target. A bad step changes none,
using $V=0$ and the terminology of
[the square estimate](Pilot-Transfers.md#only-two-kinds-of-squares).
Every square traces stays and reversals: this holds on four
good steps as there, and with a bad step use closure of at
most three single-bit changes. Lift the pilot patterns to a
tree by [reducing walks](Block-Refreshment.md#the-case-of-a-clean-cube).
A stay remains a stay, and at any lifted vertex all steps
flipping the same target go to the same tree neighbor by
the rule for appending an edge.

Cut the tree at distances from the root in a uniformly
shifted lattice of spacing $r$, using one shift throughout
the cube. In each component choose any occurring pattern
there, and let $G$ be that pattern. Its Hamming distance to
the pilot pattern is at most $2r$ since component diameters
are at most $2r$. Hence $R\le4r$. The entropy of the original
pilot pattern is $O(u^{2/3}\log(2n))$ by (3) of
[pilot transfers](Pilot-Transfers.md#only-two-kinds-of-squares).
Given that pattern the advice has at most
$\exp(O(r\log(2n)))$ possibilities by the distance bound.
This gives the entropy claim in (4).

At a vertex all edges in one group changing a specified
pilot target cross a common tree edge, cut with probability
at most $1/r$. Thus their contribution to the expected
square root in (4) is bounded by the square root of the
group size divided by $r$. The expected sum of those
square roots is $O(p\sqrt n/k^{3/2})=O(u)$ by
[the clean incidence count](Pilot-Selectors.md#flow-costs).
A change of $z_j$ on a $j$-step means a missing moving
change, so no pilot target, and hence no advice, can
change there for $j\notin S$. This proves (4) and the
assertion about (3). One can combine the estimates over
the bounded number of designation indices by independent
pilot lists and a union of the selectors.

The estimate in (4) controls the edge part of the boundary
cost in [the cell inequality](Advice-Cells.md#steps-and-squares-for-the-two-costs).
It does not control the square part there, which can also
see an unclean change transverse to a change of advice.
