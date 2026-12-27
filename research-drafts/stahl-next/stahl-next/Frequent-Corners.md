# Two frequent labels per corner carry the residual potential

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Square fitting](Square-Fitting.md#the-score-of-an-incident-edge) · [Pointwise separation](Residual-Potentials.md#pointwise-separation-without-consistent-assignments)

## Keeping a small support at the charged endpoint

Work on a fixed matching cube in a middle Johnson layer,
with the assumptions and notation of
[the square-root bound](Square-Fitting.md#a-pointwise-square-root-bound). Thus
the $C_i$ are disjoint lists of $2s$ designations, $S_i$
lists all changes, $D_i=S_i\setminus C_i$, and
$t_i=|C_i\setminus S_i|$. Write
$$
 B(x)=\sum_{j:t_j(x)>0}|D_j(x)|,\qquad
 P(x)=\#\{j:t_j(x)=0,\ |S_j(x)|=2s+1\}.
$$
On every saturated edge pay all changing designations of its
own pair and all but one label of $D_i$. On the other edges
pay for every change. In particular the unpaid label on an
inactive saturated edge ($t_i=0$) is prescribed by the lists.

For any real $T\ge0$ one can choose and charge each unpaid
label at one endpoint of its edge and split the charges into
a retained part and a remainder with these properties at
**every** corner $x$.

* At most **two** distinct retained labels are charged there.
  Every retained edge is inactive and $P(x)>T$. Its unpaid
  label occurs in at least $3P(x)/8$ of the $P(x)$ singleton
  lists $D_j(x)$ on inactive saturated edges at $x$.
* If $m_c(x)$ counts the remainder charged there by label,
  then
  $$
             \sum_c\sqrt{m_c(x)}
                  \ll 1+\sqrt{B(x)}+\sqrt T,\qquad
             \sum_c m_c(x)\ll 1+B(x)+T.                       \tag{1}
  $$

All rules can respect reversal of every sign simultaneously
if the change lists have this symmetry and the cube has
dimension at least two. For dimension one put the sole
possible charge in the remainder.

## The endpoint comparison

For label $c$ at $x$, write $p_c$ for its number of occurrences
among the $P$ singleton lists and $h_c$ for its number in
the other $D_j$. Thus
$$
              \sum_c p_c=P,\qquad \sum_c h_c=B .
$$
Put $k_c=p_c+h_c$ and $v_i=\sum_{c\in C_i} k_c$, so
$\sum_i v_i\le P+B$.
For every inactive saturated $i$ with $D_i=\{c\}$, one has
$$
           P(x)\le k_c(x)+v_i(x)+k_c(x^i)+v_i(x^i).             \tag{2}
$$
This is [the square score](Square-Fitting.md#the-score-of-an-incident-edge)
with two minor changes. Compare $i$ only to inactive saturated
$j$ at $x$, and count occurrences at both ends among
**all** $D_j$. When the two full change sets are disjoint,
the label transferred from $S_i(x)$ to $S_j(x^i)$ by (4)
there is counted regardless of whether $j$ becomes active.
As in that proof, any $j$ with $c\in C_j$ is first charged
against $c$ at index $i$ in $k_c(x)$, and $j=i$ is charged
at index $i$ in $k_c(x^i)$.

Charge the edge at the endpoint maximizing $k_c+v_i$.
All charged inactive edges at a fixed $x$ now satisfy
$$
                         p_c+h_c+v_i\ge P/2 .                  \tag{3}
$$
We may assume $P>0$. The number with $v_i\ge P/16$ is at
most
$$
             \min(P,16(P+B)/P)\ll1+\sqrt B .
$$
Put these in the remainder, counting them individually.
Among the others put those with $h_c\ge P/16$ in the
remainder too. At most $16B/P$ different labels occur
there, so their sum of square roots is at most $4\sqrt B$
by Cauchy–Schwarz. All remaining charges have $p_c>3P/8$
by (3), hence use at most two labels. Retain these for
$P>T$, and otherwise add them to the remainder at cost at
most $\sqrt{2T}$.

Finally all active charges can be put in the remainder
by [square fitting](Square-Fitting.md), at cost at most
$6\sqrt B$. The first bound of (1) follows by subadditivity,
and the second by squaring. For the symmetry use identical
tie decisions on opposite edges, as in that argument.

## The potential and its gradient

Let the full matching use all $2n$ points and let $f$
consist of $N=2ns+\Delta$ signs opposite at complements,
with $\Delta\ge0$. Let $Q$ be the mean total error in the
designations against signed point indicators on their
pairs. Take $Q$ and all the expectations below over uniform
corners, optionally averaging over any law of matchings
and designations. In particular $\mathbb E B\le4Q$.

Use $\partial_i=(I-\operatorname{flip}_i)/2$ and
$\mathcal L=\sum_i\partial_i$, with inverse zero on constants.
Write $r_i$ for $\partial_i f$ on all unpaid changes and
zero elsewhere, and $w_i$ for just its retained part. Both
are defined at **both** ends of the corresponding edges.
Set
$$
       u=\mathcal L^{-1}\sum_i\partial_i r_i,\qquad
       U=\mathcal L^{-1}\sum_i\partial_i w_i.
$$
If $A_i$ is $w_i$ at the charged endpoint and zero otherwise,
$$
       U=2\mathcal L^{-1}\sum_i\partial_i A_i .
$$
Thus its source $A$ has label support of size at most two at
each point. Both potentials are odd. We have
$$
 \begin{aligned}
       \langle f(x),u(x)\rangle &\ge\Delta
                                  &&\text{at every }x,\\
       \mathbb E\|u-U\|_1 &\ll\sqrt{1+Q+T},\\
       \mathbb E\sum_{i,c}|\partial_i U_c-w_{ic}|^2
                             &\ll 1+Q+T .                        \tag{4}
 \end{aligned}
$$
The first line is [pointwise separation](Residual-Potentials.md#pointwise-separation-without-consistent-assignments).
For the second line apply the
[first moment argument](Square-Fitting.md#integrated-derivative)
to the remainder and use (1), followed by Jensen.

For the third line, let $g$ be the vector of signed point
approximations on the designations, zero elsewhere.
The mean squared discrepancy of $r$ from the gradient of
$f-g$ is $O(Q)$. Indeed the paid gradient differs from
$\partial_i g$ on moving designations only if an endpoint
is in error, and there are at most $t_i$ further paid
changes. Sum using $\mathbb E\sum_i t_i\le2Q$. The mean
squared norm of $r-w$ is at most twice the mean total
remainder count from (1). Now $\partial U$ is the
orthogonal projection of $w$ onto gradients by commutation,
self-adjointness and idempotence of the $\partial_i$,
giving the claim.

For instance with $Q=O(\sqrt n)$ and $T=\sqrt n$, this
retains only changes charged at corners with more than
$\sqrt n$ inactive saturated directions, and loses
$O(n^{1/4})$ in mean sum norm while keeping the
$O(\sqrt n)$ energy estimate. These bounds improve
[(4) and (7) of the multiplicity cutoff](Residual-Potentials.md#selecting-the-unpaid-change)
at that scale. The two-label support statement concerns the
charged derivatives $A$. The values of $U$ after integration
could have many components.
