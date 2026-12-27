# A tenfold cover of perfect matchings needs 44 five-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $D$ be a multiset of five-sets on twelve points. Suppose that for every perfect matching at least ten members of $D$, with multiplicity, contain no matched pair. Then
$$
 |D|\ge44.
$$
In fact, for every edge $e$, writing $n_i$ for the number of members meeting it in $i$ points,
$$
 n_0+3n_1\ge81.
$$
For two disjoint edges discard members containing either edge and let $m_i$ count the remaining members meeting their union in $i$ points. Then
$$
 2m_1+5m_2\ge89.
$$

Consequently with arbitrary nonnegative integral weights of total $W$, a saving at twelve points ($W+3$ colors for demand $1+e(S)$) costs at least **44** missing incidences. Apply the [ten-loss theorem](ten-losses.md#theorem) to the multiset of deficits. This also applies to a list of possible losses dominating that multiset. Neither sharpness nor a new order exclusion follows. The conditional inequalities retain the locations of the losses.

## A cancellation on eight points

Prescribe two edges. On the remaining eight points, a four-set survives 24 of 105 matchings and a triple survives 60. A five-set never survives. Thus the sum over completions of the number surviving in excess of ten is
$$
 12(2m_1+5m_2)-1050.
$$
In particular the parenthesis is at least 88. At 88 the sum is six. For each further edge, the sum of the excess over matchings containing it is a multiple of six. Indeed on the six remaining points the counts for a triple and a pair are six and twelve, larger sets contribute zero, and the baseline is $15\cdot10$. Every positive matching therefore takes the entire excess on each of its edges. Only one matching can be positive.

Split the eight points into two fours so this matching runs across the split. The signed sum of the excess over the 24 bijections across it, with permutation signs, must vanish. Each surviving-site indicator is unchanged by exchanging two domain points both inside or both outside the site. The constant cancels as well. A single positive matching is impossible. This proves 89.

## The first edge

Given a first edge the survival probabilities on ten remaining points for a five-set and a four-set are $8/63$ and $8/21$. Averaging the two-edge bound over choices of the second edge gives
$$
 (8/63)(n_0+3n_1)\ge (4/35)89,
$$
hence 81. For a first edge $ij$ write $N=|D|$, $d_i$ for point degrees and $c_{ij}$ for pair degrees. Then
$$
 T_{ij}=N+2(d_i+d_j)-5c_{ij}=n_0+3n_1,\qquad
 \sum_{j\ne i}T_{ij}=21N.
$$
This already gives $N\ge43$.

## Two nested congruences

Assume $N=43$. The slacks $T_{ij}-81$ have row sums 12. Their residues modulo five are fixed by the degrees. At an edge with $T_{ij}=81$, the second-edge quantities $B_{kl}=2m_1+5m_2$ on the other ten points have row sums 810. Indeed a uniformly random partner of a fixed point followed by a uniform completion is a uniform matching, so their row average is $81(8/63)/(4/35)=90$.

Within the $n_a$ sites let $d_k^a,c_{kl}^a$ denote degrees. Then
$$
 B_{kl}=2n_1+2(d_k^0+d_l^0)-4c_{kl}^0+3(d_k^1+d_l^1)-8c_{kl}^1.
$$
Modulo four this is $u_k+u_l$, where
$$
 u_k=n_1+2d_k+c_{ik}+c_{jk}\pmod4.
$$
Indeed the difference between $2d_k^0+3d_k^1$ and $2d_k+c_{ik}+c_{jk}$ is minus four times the triple degree. The least nonnegative residues of $u_k+u_l-89$ modulo four must therefore have row sums at most nine.

Run [matching44.py](matching44.py) with Python 3. The enumeration is as follows.

1. Sort the twelve degrees modulo five. Their sum is zero modulo five. Subtract the least residues of the first slacks from the row budgets 12. Reject negative budgets. In units of five the remaining degrees are either all zero, eight ones, or ten twos with zeros elsewhere. In each nonzero case the positive vertices have identical degree residues. These facts are asserted or tested in the loop.
2. Up to relabeling the extra edges are a matching or a union of cycles with doubled edges allowed as cycles of length two. Run all partitions into such cycles. This gives 14 matrices.
3. Lift every degree independently modulo ten with total $215$ modulo ten. Compute the pair degrees by the displayed formula for $T$. Changing any lift by ten changes each affected pair degree by four and $n_1$ by a multiple of two. Thus it shifts all $u$ at a fixed first edge by the same even amount, preserving all second slack residues. All 28,672 assignments violate a row budget.

This proves the theorem. The only computational step in the abstract cover bound is this residue enumeration.

## Where the constant enters

In [the four profile checks](Coexistence.md#four-profile-checks), replace the final strict comparison with 42 by the strict comparison with 44, and likewise in the twelve-point individual loss tests in paid_centers.py. Replaying those changes leaves the displayed maxima unchanged. More information can be used whenever the loss sites are known. For example a proposed list of 44 losses must satisfy $5c_{ij}\le2(d_i+d_j)-37$ at every pair. A count without locations cannot make this test.
