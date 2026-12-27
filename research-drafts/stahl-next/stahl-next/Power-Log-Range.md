# A logarithmic power gain for marked prices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

All logarithms are natural unless marked otherwise.
Suppose $N$ binary labels on the $m$-sets of $2m$ points are
opposite at complements, and every Johnson edge changes at most
$2s+1$ labels, for a nonnegative integer $s$. Uniformly in $s$,
$$
      (N-2ms)_+=O\left(\frac{\sqrt m\,(\log\log m)^3}
                                   {(\log m)^{1/24}}\right).     \tag{1}
$$
In particular there is an absolute $c>0$ such that on
$KG(2k+2,k)$, for all sufficiently large $d\le k$, the exact
price at demand $d+e(S)$ is $2d+2+\sum_i e_i$ if
$$
        \min\left(k,\#\{i:e_i>0\}\right)
                           \le c d^2\frac{(\log d)^{1/12}}{(\log\log d)^6}.            \tag{2}
$$
The weights are arbitrary nonnegative integers. As in the
[price deduction](Beyond-Square-Root.md#the-price-consequence),
a saving would give $N-2ms=2d+1$ in dimension $m=k+1$, or one
can first reduce the dimension by the
[median construction for palettes](Nine-Routes.md#the-median-components-carry-actual-palettes).
Use the smaller dimension. If $m<d$, even summing the edge bound
on a shortest path to a complement is impossible. Otherwise
$\log m\ge\log d$ and $\log\log m=O(\log\log d)$ in
the stated range, so (1) gives (2) by taking $c$ sufficiently
small. In particular one may use $d^2(\log d)^a$ for **any
fixed $a<1/12$**, for all sufficiently large $d$.

The argument amplifies the separation of long binary words before
applying the [polynomial comparison](Mixed-Winding.md). Each bit
of the comparison is the parity of a random subset of the labels.
This permits a list of polynomial size while using a comparison
with only $O(\log\log m)$ slots. The exponential cost of expanding
the comparison matters for (1).

## The choice of scales

Write
$$
   \rho=(\log m)^{-1/2},\quad l=\log(1/\rho),\quad
   \epsilon=\rho^{1/12}l^3,\quad
   K=\left\lceil\log_2(\rho^{-1/6}l)\right\rceil.
$$
Assume along a sequence $m\to\infty$ that
$\Delta=N-2ms\ge2\epsilon\sqrt m$. We can take $h$ to be the
parity of the number of positive labels at a vertex.
Then the edge bound is $2s+\mathbf1_{h\text{ changes}}$.

Use the [paid sampling](Paid-Slices.md#balancing-without-a-large-density-change),
now putting in $F$ every label of individual owner error
$q_c>m^{-1/4}$. Thus $M=|F|=O(m^{3/4})$. Keep all $2ns$
designated labels with owners at free points, where $n\sim m$
and the paid dimension $t=m-n$ is $O(m^{3/4})$.
By the [concentration estimate](Concentrated-Owners.md#the-reduction)
and the bounded density in that sampling, the expected sum of
errors outside $F$ is $O(\rho\sqrt m)$. The
[endpoint comparison](Paid-Slices.md#only-the-endpoint-errors-enter)
therefore yields
$$
     Q=O(\rho\sqrt n),\qquad
     \Pr_x\{D_F(x,x^c)<\epsilon\sqrt n\}=O(\rho/\epsilon)             \tag{3}
$$
on some fixed free slice. Here $Q$ is the mean error count at
the designated labels, and $x$ is uniform in that slice.
Indeed the first assertion holds on average over the paid ground
and paid half, and the second on average by Markov's inequality
since $\sqrt t=O(m^{3/8})$. Take both quantities at most three
times their respective mean bounds. Fix the paid half for the
rest of the proof.

Independently choose $K$ random subsets of $F$. In each subset
include each label independently with probability
$$
            u_0=\frac{l^{1/4}/\epsilon}{\sqrt n}.
$$
The $K$ parities give the pattern at a vertex. Put
$$
      \Lambda=K l^{1/4}/\epsilon
                 =O(\rho^{-1/12}l^{-7/4}),\qquad p=\Lambda/\sqrt n .
$$
For the union $H$ of the subsets, inclusion of a specified label
has probability at most $p$, and inclusion of two distinct
specified labels at most $p^2$. This also holds using only some
of the $K$ subsets. The random lists for disjoint sets of slots
are independent. Throughout the analytic estimates we use this
**unconditioned** law.

## Uniform estimates for large lists

Use the notation of [the free-square bounds](Free-Squares.md)
and write $\mathcal N$ for the [mixed norm](Mixed-Lift.md), with
averaging over the sampled subsets inside the second norm over
the matching and vertex. Consider any antisymmetric cochain of
absolute value at most one on patterns from a sublist of slots.
For fixed subsets it is also a function of the raw patterns on
the selected labels.

Two changes allow the large $M$ in (3). Use truncation threshold
$D=\lceil\sqrt n\rceil$ instead of $\lceil\sqrt n+M\rceil$.
On a bad edge replace $d_i$ in the sampling bounds and in $B$
by $d_i^*=\min(d_i,D)$, still using the true count in the Hamming
inequality. Indeed the probability of activity is at most $p d_i^*$,
and the probability of two distinct sampled changes on specified
edges is at most $p^2 d_i^*d_j^*$. If one count was clipped,
simply use the activity bound on the other edge since $pD\ge1$.
When grouping changes on a good edge by their label $c$, the
probability of sampling $c$ together with a distinct change
on a given bad edge is at most $p^2 d_i^*$ for the same reason.
This explains the use of the clipped count also in the grouped
summations in (4) and (12) of the free-square proof.

We have
$$
\begin{aligned}
    \mathbb E B+\mathbb E(T+b)&=O(\rho\sqrt n),&
        \mathbb E V^2&=O(\rho),\\
    \Pr(G\ne0)&=O(\rho),&
        \mathbb E (\lambda B/\sqrt n)^2&=O(\rho).
\end{aligned}                                                  \tag{4}
$$
Indeed the [mutual pair proof](Free-Squares.md#incoming-and-outgoing-errors)
gives $\mathbb E V^2=O((1+DQ)/n)$. The proof of (6) there bounds
the exceptional probability by $O(Q/\sqrt n)$. For the last
estimate use $B/\sqrt n\le4T/\sqrt n+2V$ and $\lambda T/\sqrt n\le1$.

For a cochain $w$ and its cutoff $w'$ we claim
$$
 \begin{aligned}
  \mathcal N(w)&=O(\Lambda),&
  \mathcal N(w-w')&=O(\Lambda\sqrt\rho),\\
  \mathcal N(C)&=O(\Lambda^2\sqrt\rho),&
  \mathcal N(A)&=O(\Lambda^2),
 \end{aligned}                                                  \tag{5}
$$
where $A_{ij}=D_i w'_j-D_j w'_i$ at the natural corners and
$C$ is the assigned matrix with $A_{ij}=D_iD_j C_{ij}$ in
[the directional cofill](Free-Squares.md#a-directional-cofill-with-two-norms).
Here $D_i$ as an operator denotes half the difference at a
flip. On good edges the conditional mean norm of the activation
indicators is $O(\Lambda)$ by the exchange array, outside the
exponentially small exception. The discarded factor on these
edges is at most $1-\lambda(x)+1/\sqrt n$, of second norm
$O(\sqrt\rho)$. Bad edges have activation norm in $\mathcal N$
at most $\sqrt{p\mathbb E B}=O(\sqrt{\Lambda\rho})$. This proves
the first line. The assigned contribution from the unweighted
circulation has conditional mean norm
$O(\Lambda^2\lambda B/\sqrt n)$ by (4) of the free-square proof
with the minimum cutoff. The additional contribution in (8)
there has conditional mean norm
$O(\Lambda(1+V)\mathbf1_{G\ne0})$. Thus (4) here gives the bound
for $C$. For $A$ apply the
[natural corner proof](Free-Squares.md#a-bound-at-the-natural-corners).
The input estimates there with the new truncations are unchanged,
and every term of the upper bounds for the norm is proportional
to $p^j$ with $0\le j\le2$. This includes the square roots from
Jensen. In particular its (13) uses
$\mathbb E(\lambda B^2/n)=O(1)$, since
$\lambda B^2/n=O(T/\sqrt n+V^2)$. Replacing $1/\sqrt n$ by
$p$ in those upper bounds costs at most $\Lambda^2$. All
exceptional terms are exponentially small times polynomial factors.

## Rate for integrating each product

For brevity put $r=\sqrt\rho\log(2/\rho)$. The potential $P$
for $w$ constructed in [the mixed lift](Mixed-Lift.md#the-potential-and-its-integer-values)
satisfies
$$
      \mathcal N(P)=O(\Lambda),\qquad
      \mathcal N(\delta P-w)=O(\Lambda^2 r),\qquad
      \mathbb E\mathbb E_H\operatorname{dist}(P,\mathbb Z)
                            =O(\Lambda^2 r).                    \tag{6}
$$
Use (5) and split the noise integral at $1-\rho$. The natural
matrix costs $O(\Lambda^2\sqrt\rho)$ on the final interval,
the assigned one $O(\Lambda^2\sqrt\rho\log(1/\rho))$ on the
first. The potential norm and the constant shift making it
nearly integral follow by the same dual estimates as in that
proof.

For each product of two independent cochains the two errors
in [the mixed area formula](Mixed-Lift.md#a-mixed-area-formula)
have respective costs
$$
               O(\Lambda^4 r),\qquad O(\Lambda^3 r).            \tag{7}
$$
In the first bound, products of an edge error with a natural
square norm cost at most
$O(\Lambda^2 r)O(\Lambda^2)$. Products of a potential with an
assigned square norm cost $O(\Lambda)O(\Lambda^2\sqrt\rho)$,
and the remaining products are no larger. In the second bound
the edge replacement costs are at most
$O(\Lambda^2 r)O(\Lambda)$ by (5),(6). To multiply the distance
to the integers by an independent edge cochain, use the
$O(\Lambda)$ conditional mean norm on the good edges with the
**first** moment in (6). On bad edges use the bound $1/2$ on
the distance and $p\mathbb E B=O(\Lambda\rho)$ for the mean
activation norm, counting every activated bad edge once.
This gives the second bound without losing a square root.

## Applying the winding test

Use the [integer comparison and edge field](Mixed-Winding.md#an-integer-comparison-of-two-patterns)
with $\ell=K$ and the two patterns given by the sampled parities
at $x,-x$. Denote the comparison by $T_0$, to distinguish it
from the truncated error count above. Use $z(x)=(-1)^{T_0}$
where the patterns are distinct and zero otherwise. In the
[field construction](Mixed-Winding.md#applying-the-comparison-to-the-two-complementary-patterns)
use an expansion into at most $K^2 2^K$ signed products.
Indeed expand each factor as
$$
                        1-A_i-B_i=(1-A_i)-B_i .
$$
Each slot in each term still occurs on just one side. The
first side can have complemented bits $1-A_i$. In the
corresponding edge readings use their differences when this
is the distinguished slot and their values otherwise, with
the same rule of setting the reading to zero when another
factor changes. These are still integer cochains bounded by
one. On elementary steps the mixed differences are exactly
the same by distributivity. Thus all the identities for
elementary steps, including the uniform bound $24$ on
$|\Gamma|$, hold unchanged, and on general steps expansion
gives $|\Gamma|=O(1+K^2 2^K)$. There are fewer than $2^K$
terms in the polynomial and at most $K^2$ ordered choices in
each. The two cochain factors still use independent randomness. It follows by (7)
that the combined cost for the assigned errors between field
circulation and $\Gamma$, and the errors in the edge congruence
before applying the elementary-step rule, is at most
$$
                       O(K^2 2^K\Lambda^4 r)=o(1).              \tag{8}
$$
Indeed $2^K=O(\rho^{-1/6}l)$ and $K=O(l)$, so the
bound is $O(l^{-3})$.

Restrict the [winding test](Mixed-Winding.md#a-test-allowing-zeros)
to the event that no label occurs in two different subsets.
Its complement has probability at most
$M\binom K2u_0^2=O(m^{-1/4}\Lambda^2)=o(1)$. That is, multiply
the test inequality by the event indicator before averaging.
All upper estimates of nonnegative errors such as (8) can
continue to use the unrestricted law. On the restricted event
each good edge, on either sheet, changes at most one slot.
Two distinct changed slots must come from distinct labels.

### Contributions involving bad edges

Write $B_*$ for the sum of the two clipped bad counts at
$x,-x$, and $K_*$ for the corresponding sum of square roots
of good multiplicities. Thus $\mathbb E B_*=O(\rho\sqrt n)$
and $K_*=O(\sqrt n)$ off the exponentially small exception.
The bounded edge phase error on edges with a projected bad
change costs at most $O(p\mathbb E B_*)=O(\Lambda\rho)$.
For squares with a projected bad change, use the
[three assignments](Mixed-Winding.md#squares-with-a-bad-change).
Before multiplying by the maximum absolute value of $\Gamma$,
their combined conditional cost is
$$
               O(p B_*+p^2 B_*K_*+\sqrt n\,p^2 B_*).
$$
Indeed two adjacent sides with projected bad changes are counted
at their common corner. A bad change and a distinct good change
on adjacent sides use the grouped estimate with a specified
good label and a distinct sampled change on the bad edge.
If the distinct good change is simultaneous on the same side,
the same sampling bound applies and we allow all $n-1$ incident
squares. The square root in the assigned norm then costs at
most $\sqrt n$. These arguments also cover cancellation of
raw toggles inside a parity, because a changed slot always
has a raw witness. Since $|\Gamma|=O(1+K^2 2^K)$, these terms
cost $O((1+K^2 2^K)\Lambda^2\rho)=o(1)$.

### The elementary steps

On squares with only good projected changes, each pattern traces
a tree of elementary steps. Indeed an alternating square of
two slots would have all four edges good on the corresponding
sheet, each changing a single raw label. These raw steps would
have to alternate between two labels by closure and the
absence of immediate reversals in the projection. This is
[impossible](Free-Squares.md#the-squares-with-nonzero-circulation).

Thus [cancellation on the two trees](Mixed-Winding.md#cancellation-on-a-product-of-trees)
shows that a nonzero $\Gamma$ requires at most four differing
slots at every corner. In this case $|\Gamma|\le24$ and one
can assign at a corner with distinct slot changes on consecutive
steps. These bounds are independent of $K$. The remaining edge
phase errors require a good projected change and at most two
differing slots at the initial corner by the elementary
congruence in that proof.

At a corner with $D_F(x,-x)\ge\epsilon\sqrt n$, a single parity
agrees between the two patterns with probability
$$
                \frac{1+(1-2u_0)^{D_F(x,-x)}}2
                         \le \theta=\frac{1+e^{-2l^{1/4}}}2.
$$
This is the even-count probability in independent Bernoulli
sampling. Even if membership of specified labels is required
in one or two specified subsets, the other $K-2$ or more
subsets are unaffected. By the union bound the probability of
at most four differing slots is then $O(K^4\theta^K)$. At
all other corners use one instead. Write
$$
   J(x)=\mathbf1_{D_F(x,-x)<\epsilon\sqrt n}
                        +C K^4\theta^K
$$
with sufficiently large absolute $C$. Specifying the witness
slots and summing over them shows that a given label is sampled
and at most four slots differ with probability at most $pJ(x)$.
For two specified distinct labels the corresponding bound is
$p^2 J(x)$.

As in the [near-collision count](Mixed-Winding.md#counting-near-collisions),
sum the square roots of the possible direction multiplicities,
using one good witness for an edge and two distinct good witnesses
for a square. The conditional cost is at most
$C'(pK_*+p^2 K_*^2)J(x)$. Therefore by (3) its mean is
$$
            O\left(\Lambda^2(\rho/\epsilon+K^4\theta^K)\right)
                         +o(1)=o(1).                            \tag{9}
$$
Indeed $K e^{-2l^{1/4}}=o(1)$, so
$\theta^K=O(2^{-K})=O(\rho^{1/6}/l)$ and
$\Lambda^2 K^4\theta^K=O(l^{-1/2})$. Also
$\Lambda^2\rho/\epsilon=o(1)$.

Finally the mean of $|z|^2$ restricted to the no-repeat event
is $1-o(1)$, by (3), the same parity agreement estimate and the
probability of a repeat. This contradicts the winding test,
whose right side tends to zero by (8), the bad-edge bounds
and (9). This proves (1).
