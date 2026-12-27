# Median costs under a reversible fold

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Reversible fold](Reversible-Folds.md#a-single-pair) · [Complete fold](Complete-Fold.md)

## Arbitrary tests in the transverse graph

Use the notation of the [one-pair construction](Reversible-Folds.md#a-single-pair).
Let $z$ range over finitely many transverse states with an
arbitrary probability distribution $\mu$. For a weighted
binary list $P$ put
$$
  V_\mu(P)=\min_{\lambda}\mathbb E_{z\sim\mu}D(P(z),\lambda),
$$
the total weight of minority probabilities, with the
minimum over constant lists. Write $H_0,H_1$ and $e_0,e_1$
for the two layers. With $A=H\circ\pi$ from the reversible
fold one has
$$
   \sum_{j=0}^1\mathbb E_\pi V_\mu(A_j)
        \ \le\ \sum_{j=0}^1\big(V_\mu(H_j)+V_\mu(e_j)\big).      \tag{1}
$$
There is no assumption on distances in the transverse
graph. It suffices that on each fiber
$$
      D(H_0(z),H_1(z))\le1+t(z),
             \qquad t(z)=D(e_0(z),e_1(z)).
$$

For the proof add a virtual fiber. Give its two sides
error lists $a_0,a_1$ minimizing the two error costs and
output lists $h_0,h_1$ minimizing the two output costs.
Use the same clocks there. There is **no** need for any
distance bound between $h_0$ and $h_1$.

For a fixed $z$ let $U$ be the union of the changing error
sets on the actual and virtual fibers, with weight $u$.
Write $m$ for the weight of the errors changing on both
fibers with reversed orientations, plus half the weight
of the symmetric difference. Then
$$
                       2m\le D(e_0(z),a_0)+D(e_1(z),a_1).
$$
Starting at corresponding sides, the probability of ending
on different sides is
$$
                                  \frac{m}{1+u}.                \tag{2}
$$
Indeed while on corresponding sides the rate of a transition
to different sides is $m$, and while on different sides
the reverse rate is $u-m$. This follows bit by bit from the
two half-rate clocks. Stopping at rate one gives (2).

Start on a common fair side. The virtual fiber ends on a fair
side $J$, by reversibility. Compare the actual output with
$h_J$ via $H_J(z)$, using only the distance on the **actual**
fiber. The mean cost is at most
$$
      \frac12\sum_{j=0}^1D(H_j(z),h_j)
                 +\frac m{1+u}(1+t(z))
          \le \frac12\sum_{j=0}^1
                    \big(D(H_j(z),h_j)+D(e_j(z),a_j)\big).
$$
For each fixed starting side and clock realization the
predictor $h_J$ is common to all $z$. Hence averaging proves
(1).

## Retaining all unprocessed square inequalities

For four lists at the corners of a square, write $V$ for
**half** the sum of the distances to a coordinatewise
median. Thus each bit of weight one contributes $0,1/2,1$
according as its minority multiplicity is $0,1,2$.
Equivalently
$$
           V=\text{mean diagonal distance}
                         +\text{weight of checkerboard bits}.    \tag{3}
$$
A checkerboard bit alternates around all four edges.
Writing $C$ for their total weight and $S$ for the weight
of bits with a single minority corner, we also have
$$
                  V=\tfrac12\sum_{\rm edges}D-C-S/2 .
$$
Both formulas follow by listing the cuts of four corners.

For the [Johnson palette](Complete-Fold.md#all-moving-errors-can-be-folded-at-once)
of edge bound $b=2s+1$, every square of disjoint exchanges
satisfies
$$
                              V\le 2b-1.                        \tag{4}
$$
With a checkerboard bit this follows from the second
formula and integrality. Without one, a violation gives
diagonal distances $2b$ and at least $2b-1$ by (3). The first
forces all four edges to have length $b$. Hence the other
diagonal is even by Hamming parity, so it too has length $2b$.
This is impossible by the
[common neighbor argument](Complete-Fold.md#the-last-square).

In the reversible construction, after **any number** of
folds the weighted table on the unprocessed Johnson layer
retains (4) on every square there. Indeed the designated
point bits of the pair currently being folded are fixed
on each transverse layer, so the median costs of those
designations agree with the error costs on the square.
Apply (1) to its four vertices with equal weights, and
average over the old coordinate and the random table as
in the [successive procedure](Reversible-Folds.md#successive-folds-with-uniform-movement).
The same proof applies to any distribution on unprocessed
states, preserving its original bound on $V_\mu$.
The identities are unchanged by
[undoing the translations](All-Reversible.md#translate-and-undo-the-translation)
when taking these averages.

## A complete fold on the remaining weighted layer

In a weighted table it suffices to have (4) for the
squares involving the pair to be folded, together with the
edge bounds $b$ and total designation weight $2s$ on
that pair. In particular we may take the weighted table
from the preceding paragraph. Every nonconstant error
fiber can be collapsed completely with the transverse
bound of the [complete fold](Complete-Fold.md), despite
loss of integrality.

Use the same rule, now giving each designation independent
exponential priority of rate its weight, so the first
element of a union is sampled proportionally to weight.
Ignore zero weights. As in
[the transverse calculation](Complete-Fold.md#priority-and-the-transverse-cost),
use $u$ for union weight, $m$ for reversal weight plus
half the symmetric difference, and $v$ for the weight
of error discrepancies outside the union. Write $d_0$
and $d_1$ for the mean transverse and diagonal distances
on the remaining names $H$ before this fold. We have
$$
                 d_0\le b-m-v,\qquad d_1\le b+u-m .            \tag{5}
$$
For the second inequality use (3),(4). The contribution
of the designations to $V$ is $2s-u+m$.
Indeed an error changing on both fibers in the same
orientation gives a constant designated bit. With opposite
orientations it gives a balanced one. An error changing
on just one fiber gives minority multiplicity one. All
others give balanced bits. Thus
$d_1\le V(H)\le2b-1-(2s-u+m)=b+u-m$.

When $u>0$ the new expected mean transverse distance is
$(1-m/u)d_0+(m/u)d_1$, at most $b$ by (5). For $u=0$
it remains $d_0$. On the pair being folded the bound one
holds in every sample, with zero cost on every fiber with
a positive changing error weight.

The new mixed squares of this pair and one transverse
direction also satisfy $V\le b$ in expectation. Indeed
if $u>0$ at least one fiber is constant after the fold,
so $V$ equals the mean transverse distance for that
square, by inspection of its bit patterns. For $u=0$ the
designations already contributed $2s$ to $V$, and (4)
suffices. This proves the mixed square claim.

This establishes a complete fold **after** arbitrary
reversible folds, on the table indexed by the earlier
coordinates and seeds. It does not prove that a complete
fold in turn preserves (4) for all the remaining unprocessed
squares.
