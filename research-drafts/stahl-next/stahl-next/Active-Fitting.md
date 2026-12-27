# A square-root bound for sparse surplus at moving errors

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Active-direction paths](Active-Paths.md) · [Local fitting](Local-Transfers.md#the-local-estimate)

## Result

Use $s$ disjoint designated labels per point on a middle
Johnson layer of $2n$ points. The palette has edge Hamming
cost at most $2s+1$. Write $e$ for the error bits of the
designations in comparison with any fixed signed point bits,
and $F$ for the other labels. Let $Q$ be the mean number of
errors. No complement rule is needed.

Choose a uniform matching and then a uniform transversal $x$.
Write $t_i(x)$ for the number of errors owned in pair $i$
changing on its flip, and $a_i=\mathbf1_{\{t_i>0\}}$.
Choose a sublist $G$ of $(F,e)$, allowed to depend on the
matching but fixed over its cube. Put $M_i(x)=\varnothing$
if $a_i(x)=0$. Otherwise put in $M_i(x)$ every bit of $G$
changing on the flip of $i$, except errors owned in $i$.
Assume each bit belongs to at most $T$ sets $M_i(x)$ at
any corner, $T\ge1$.

Then
$$
   Z=\mathbb E\#\{i:|M_i(x)|>t_i(x)\}
                 \ll \sqrt{T(1+Q)}\log(2n).                    \tag{1}
$$
For $Q=O(\sqrt n)$ this gives
$O(n^{1/4}\sqrt T\log(2n))$ on these fixed sublists. The
[earlier local bound](Local-Transfers.md#the-local-estimate)
allows the sublist on an edge to be chosen adaptively,
and thus applies to a larger class of choices.

## Variation of the lists

Write $L_j(x)$ for **all** changes in $(F,e)$ on direction
$j$, including moving errors. Then
$$
      |L_j|\le1+2t_j,\qquad |M_i|\le1+t_i.
$$
Use $v_{ij}$ as in [the interaction estimate](Active-Paths.md#application-to-moving-errors),
the indicator of an error in pair $i$ changing on direction
$j$. In particular the proof there gives
$$
 \sum_{i\ne j}\mathbb E\big[
 a_j(x)v_{ij}(x)+a_j(x^i)v_{ij}(x)\big]\ll 1+Q .                \tag{2}
$$
As a consequence,
$$
 \sum_{i\ne j}\mathbb E\, a_j(x)
       \left(\min\{|t_i(x)-t_i(x^j)|,1\}+
                    |M_i(x)\mathbin\triangle M_i(x^j)|\right)
                         \ll T(1+Q) .                           \tag{3}
$$

Indeed a change of $t_i$ requires $v_{ij}(x)+v_{ij}(x^i)>0$.
For the list change put $C_{ij}=M_i(x)\cup M_i(x^j)$.
An element in the symmetric difference must lie in
$L_j(x)$ or $L_j(x^i)$, with at most one exception if
$a_i$ changes. To see this, compare the status of the
bit at the two ends of both $i$-edges. If the bit
changes on both $i$-edges but only one is active, charge
it to the at most one nonmoving change on the inactive
edge.

The intersection with $L_j(x)$ costs at most
$2T(1+2t_j)$ on summing over $i$, by the two endpoint
multiplicity bounds. Restricting to $a_j(x)=1$ gives mean
total $O(TQ)$ since $\mathbb E\sum t_j\le2Q$. For the
other intersection translate $x$ by $i$, which keeps
$C_{ij}$ unchanged. This leaves the same bound except
when $a_j(x)=0$ and $a_j(x^i)=1$. Then $|L_j(x)|\le1$.
To count this exception it suffices to sum
$$
       (v_{ji}(x)+v_{ji}(x^j))(a_i(x)+a_i(x^j)),
$$
since the first factor detects a change of $a_j$ and
the second is necessary for a nonempty $C_{ij}$. This
sum is $O(1+Q)$ in expectation by (2) with the indices
interchanged, translating $x$ by $j$ where needed.
This proves (3).

## Switching selected directions in order

Put $b_i(x)=\mathbf1_{\{|M_i(x)|>t_i(x)\}}$. This is an
own-flip invariant test. Its interaction sum in
[the active path estimate](Active-Paths.md#a-bound-with-interactions-between-tests)
is $O(T(1+Q))$ by (3). Use independent marks $\eta_i$ of
probability $\theta$ and, visiting directions in order,
flip $i$ if $\eta_i b_i(X_i)=1$, where $X_i$ is the
current state. Start from $X$ uniform, call the end $Y$
and the number of switches $K$. Each step is a bijection
for fixed marks, so $\mathbb E K=\theta Z$.

The active path bound still holds when the decisions are
made at the current state, giving
$$
 \mathbb E (D(f(X),f(Y))-2sK)_+
    \ll \sqrt{\theta Z(1+\theta^2 T(1+Q))\log(2n)}
                        +\theta^2 T(1+Q),                      \tag{4}
$$
where $f$ denotes the original palette. Here are the
changes needed in the proof. Use $I_i=\eta_i b_i(X_i)$
in place of the test at the initial state. Its difference
from $\eta_i b_i(X)$ has expected total $O(\theta^2 T(1+Q))$
by the same telescoping as in
[the auxiliary bijections](Active-Paths.md#comparison-with-a-sequence-of-bijections)
with all the auxiliary coins set to one. Thus the total
discrepancy with $J_i$ in that proof is bounded by the
same order by the triangle inequality. Independence from
the current coin still holds. This suffices for the
remaining calculation, including integration near the
two endpoints.

## A lower bound along the actual switches

On every switched step $i$, all $t_i(X_i)+1$ available
changes outside the moving designations occur in $M_i(X_i)$.
Keep these occurrences as marks of changed labels. The mean
number absent from their respective original lists $M_i(X)$
is $O(\theta^2 T(1+Q))$. Indeed bound it by
$$
       \mathbb E\sum_i\eta_i|M_i(X_i)\mathbin\triangle M_i(X)|
$$
and telescope over earlier switches, using (3) and uniformity
of each current state conditional on all marks.

Discard those absent occurrences. Also discard any original
occurrence if another direction with that occurrence was
marked by $\eta$, or if the occurrence is an error whose
owner direction was marked by $\eta$. These discards cost
$O(\theta^2 TQ)$ in expectation by the original multiplicity
bound, independence, and
$\mathbb E\sum_i|M_i(X)|\le4Q$. Thus if $U$ is the number
discarded from the actual switches,
$$
                    \mathbb E U\ll\theta^2 T(1+Q).
$$

The moving designations contribute at least
$2sK-\sum_{i\ {\rm switched}}t_i(X_i)$ before subtracting
hidden changes at their other steps. The retained marks
give distinct labels outside these designations. Their
changes count unless canceled by other steps. All hidden
changes charged against the moving designations and all
such cancellations are among the discarded occurrences,
since the surviving marks have distinct labels and no
owner in the switched set. Thus
$$
                  D(f(X),f(Y))\ge 2sK+K-2U .
$$
Together with (4) and $\theta=(T(1+Q))^{-1/2}$ this gives
$\theta Z\ll \sqrt{\theta Z\log(2n)}+1$, proving (1).
