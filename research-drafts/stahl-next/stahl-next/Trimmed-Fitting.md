# Fitting the changes on active edges by trimming graphs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Graph trimming](Stable-Trimming.md) · [Fixed sublists](Active-Fitting.md) · [Local assignments](Local-Transfers.md)

## A bound using both endpoint multiplicities

Let $f$ be a binary palette on the $n$-sets of $2n$ points
with exchange distance at most $2s+1$, for an integer $s\ge0$.
At each point designate $s$ labels, all disjoint, and write
$e$ for their error bits against fixed signed point comparisons.
Write $Q=\mathbb E|e|$ and $F$ for the remaining labels.
The estimates also apply with fewer designations by adding
distinct constant dummy bits to fill the deficits. This adds
half the total deficit to $Q$ and makes the deficits count
as moving errors on each affected edge.

Use a uniform matching and a uniform transversal $x$. Write
$t_i(x)$ for the number of errors owned in pair $i$ changing
on its flip, and $a_i=\mathbf1_{\{t_i>0\}}$. Let $L_i(x)$
list the changes on that edge in $(F,e)$, and $D_i(x)$ the
same list with the moving errors removed. We have
$$
   |D_i|\le 1+t_i,\qquad |L_i|\le1+2t_i,\qquad
                      \mathbb E\sum_i t_i\le2Q .
$$
For each label $c$ count its multiplicity on the active edges
$$
       \kappa_c(x)=\#\{i:a_i(x)=1,\ c\in D_i(x)\},\qquad
       H_{ic}(x)=\max(\kappa_c(x),\kappa_c(x^i)).
$$

For $1\le T\le n$ and $d\ge1$, let $Z_{T,d}$ be the expected
number of directions $i$ satisfying
$$
   1\le t_i\le d,\qquad |D_i|=1+t_i,\qquad
                  H_{ic}\le T\quad\text{for every }c\in D_i .
$$
Then
$$
          \boxed{Z_{T,d}\ll
           \sqrt{(T+d)(1+Q)}\,\log^{3/2}(2n).}                  \tag{1}
$$
The list of low multiplicity labels can change with the
location in the cube. The argument constructs symmetric
sublists containing the required entries and controls their
total variation along active directions.

## Comparing a graph with a permutation of itself

We use the interaction bound
$$
 \sum_{i\ne j}\mathbb E\, a_j(x)
       \mathbf1_{\{t_i(x)\ne t_i(x^j)\}}\ll1+Q.                 \tag{2}
$$
Indeed a difference requires some error owned in pair $i$
to change on the $j$-edge at $x$ or at $x^i$. Apply (2)
of [the fixed-sublist proof](Active-Fitting.md#variation-of-the-lists),
translating $x$ by $i$ in the second term. The same estimate
holds with $a_i$ in place of $t_i$ inside the indicator.

For a fixed matching and label $c$, take the graph $G_c$
on the whole cube containing all edges $x,x^i$ where
$1\le t_i(x)\le d$ and $c\in D_i(x)$. Use the weights $w_c$
of [stable trimming](Stable-Trimming.md#fractional-weights)
with parameter $T$. For every $j$ permute the vertices by
$$
               P_j(x)=
                \begin{cases}
                  x^j & a_j(x)=1,\\
                  x & a_j(x)=0 .
                \end{cases}
$$
This is an involution. The image of $G_c$ is a simple graph
of maximum degree at most $n$, even when its edges are no
longer cube edges. Its weights are the permuted weights.

The total weight in $G_c$ missing from $P_j G_c$ satisfies
$$
 \mathbb E_{\rm matching}\,2^{-n}\sum_{j,c}
         \sum_{E\in G_c\setminus P_j G_c} w_c(E)
                              \ll (T+d)(1+Q).                  \tag{3}
$$
To see this, consider $E=\{x,x^i\}\in G_c$. The cases $i=j$
and both ends inactive in direction $j$ need no charge.

* If exactly one end is active in direction $j$, the weights
  sum to at most $d+1$ over $c$. The event requires
  $a_i(x)=1$ and $a_j(x)\ne a_j(x^i)$, so (2) with the
  indices interchanged bounds the cost by $O(d(1+Q))$.
* If both ends are active, $P_j E$ is the parallel $i$-edge
  at $x^j$. If $t_i$ changes, charge at most $d+1$ as
  before, now using (2) in its displayed order.
* Otherwise the value of $t_i$ is still allowed. A label
  missing on the parallel edge has to occur in $L_j(x)$ or
  $L_j(x^i)$. Charge at such an endpoint. For a given
  endpoint, direction $j$ and label $c$, the weights over
  $i$ sum to at most $2T$ by trimming. The mean total is
  $O(TQ)$ since $\sum_j a_j |L_j|\le3\sum_j t_j$.

This proves (3). The weight missing in reverse is the same.

## Coupled selection and switching

Use a single independent uniform threshold in $[1/2,1]$
for all the weights, retaining those at least the threshold.
Write $M_i(x)$ for the list of labels retained on $x,x^i$.
Every label has multiplicity at most $4T$ at every corner.
Every edge tested in $Z_{T,d}$ keeps its whole $D_i$, since
the degrees in each relevant graph at both ends are at
most $T$.

With expectation now also over the threshold,
$$
 \sum_{i\ne j}\mathbb E\, a_j(x)
      \left(\mathbf1_{\{t_i(x)\ne t_i(x^j)\}}+
                    |M_i(x)\triangle M_i(x^j)|\right)
       \ll K_0,\qquad K_0=1+(T+d)(1+Q)\log(2n).                \tag{4}
$$
Indeed the first term is (2). When both ends of the $i$-edge
are active in direction $j$, the list differences are exactly
comparisons of the selected graphs with their images by $P_j$.
Their expected sum is bounded by (3) times $O(\log(2n))$ by
[the sensitivity bound](Stable-Trimming.md#a-first-moment-sensitivity-estimate),
counting each edge at most twice for its two ends. When
$a_j(x)\ne a_j(x^i)$, simply bound the list difference by
$(d+1)(a_i(x)+a_i(x^j))$. This costs $O(d(1+Q))$ by (2),
using that the crossing event is unchanged on flipping $j$.

For clarity, put $b_i=\mathbf1_{\{|M_i|>t_i\}}$ and
$Z=\mathbb E\sum_i b_i\ge Z_{T,d}$. We have $b_i\le a_i$
and $b_i$ is invariant on flipping $i$. From $X$ uniform,
mark each direction independently with probability $\theta$.
Visit the directions in order, switching a marked direction
if $b_i=1$ at the current state. Each operation is a
bijection for fixed marks and threshold, so the number of
switches $K$ to the final corner $Y$ has mean $\theta Z$.
By (4) the interaction sum for the $b_i$ is $O(K_0)$.
The [switching estimate](Active-Fitting.md#switching-selected-directions-in-order)
therefore gives
$$
 \mathbb E(D(f(X),f(Y))-2sK)_+
       \ll\sqrt{\theta Z(1+\theta^2 K_0)\log(2n)}
                                                +\theta^2 K_0 .
$$

At each switch the list $M_i$ contains all $1+t_i$ changes
outside the moving designations. As in
[the lower bound for the switches](Active-Fitting.md#a-lower-bound-along-the-actual-switches),
discard occurrences missing from the original $M_i(X)$.
Their expected count is $O(\theta^2 K_0)$ by telescoping
(4) over earlier switches. Also discard original occurrences
whose label occurs in another marked original list or whose
owner is in another marked pair. These cost
$O(\theta^2(4T+1)Q)$ by multiplicity and
$\mathbb E\sum_i |M_i(X)|\le4Q$. If $U$ counts the discards
on actual switches, $D(f(X),f(Y))\ge 2sK+K-2U$, since
remaining occurrences are distinct and outside the moving
designations, with cancellations costing only discards.
Taking $\theta=K_0^{-1/2}$ gives
$\theta Z\ll\sqrt{\theta Z\log(2n)}+1$, proving (1).

## A smaller contribution to the residual potential

Pay all moving designation changes and use their $t_i$
vacant slots for $D_i$. On a saturated active edge, where
$|D_i|=1+t_i$, leave unpaid a single $c\in D_i$ maximizing
$H_{ic}$, breaking ties by a fixed label order. Charge its
incidence at an endpoint attaining the maximum, breaking
endpoint ties arbitrarily. Let $m_c(x)$ count the charges
at $x$. Then
$$
  \mathbb E\sum_c\sqrt{m_c(x)}
     \ll Z_{T,d}+Q/d+Q/\sqrt T .                                \tag{5}
$$
Indeed, directions with $t_i>d$ or with all multiplicities
small as in (1) can be counted individually. The other
charges are at corners where $\kappa_c>T$, and hence cost
at most $\sum_c\kappa_c/\sqrt T$ at each corner. The mean
of $\sum_c\kappa_c$ is at most $4Q$.

For $Q\le n^2$ this gives
$$
       \mathbb E\sum_c\sqrt{m_c(x)}
                 \ll (1+Q)^{3/4}\log^{3/4}(2n).                \tag{6}
$$
For $Q\le\log^3(2n)$ count all active edges individually.
Otherwise take $T=d=\sqrt Q/\log^{3/2}(2n)$ when $n\ge2$,
using the trivial bound for $n=1$. In particular $Q=O(\sqrt n)$
gives $O(n^{3/8}\log^{3/4}(2n))$, improving the
[earlier $O(n^{3/7})$](Local-Transfers.md#the-local-estimate)
for the unpaid part of the active edges.

View the palette as signs and write $r_i$ for its signed
unpaid derivative on active edges only, zero elsewhere.
Use $\partial_i=(I-\operatorname{flip}_i)/2$ and
$\mathcal L=\sum_i\partial_i$. With the inverse zero on
constants, the same bounds hold for
$$
             \mathbb E\left\|
               \mathcal L^{-1}\sum_i\partial_i r_i
                       \right\|_1 .
$$
Indeed if $B_i$ keeps $r_i$ just at the charged endpoint,
$r_i=2\partial_i B_i$, so the
[first moment operator bound](Free-Squares.md#a-directional-cofill-with-two-norms)
costs at most $\pi$ times the left side of (5).
When the original palette is opposite at complements, the
unpaid choice agrees on complementary edges, even with the
dummy bits since their error changes are independent of
the corner. Thus this is exactly the active part of an
[antipodal residual potential](Residual-Potentials.md#pointwise-separation-without-consistent-assignments).
