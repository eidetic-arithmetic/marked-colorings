# Allocating exchanges to circular orders

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Changes of several signs](Tree-Pfaffians.md#the-allocation-theorem) ·
[Time simplices](Tree-Frequencies.md#a-common-zero-on-the-time-simplices) ·
[Alternation about a median](Cyclic-Deletion.md#a-theorem-for-arbitrary-signed-weights)

## A cycle condition on the actual visits

Put $n=2m\ge4$, $k=m-1$ and $l=2k+1$. Prescribe **any**
circular order of the complementary pairs of $m$-sets of
$n$ points. There are at least
$$
                             2^{k+1}l!
$$
ordered tree paths to a complement with the following property.
On the $l$ visited pairs, let $\sigma$ be the cyclic successor
along the path and $\tau$ the successor in the prescribed
order restricted to the visits. Then
$$
                         \sigma\tau^{-1}\text{ is one cycle}.   \tag{1}
$$
In particular the two orders have no common directed adjacency.
The visits here are the first $l$ sets, on distinct complementary
pairs by [the tree condition](Tree-Errors.md#the-law).

Here is a simultaneous version. Take any list of circular orders
and antipodal signings, in any combination, with nonnegative
integer quotas $r_j$ summing to $k$. There is one ordered tree
path with the following allocation **after deleting any one
exchange**. Partition the other exchanges into sets $F_j$ of
sizes $2r_j$.

* For a signing, every exchange in $F_j$ changes its sign.
* For an order, draw only the exchanges in $F_j$ on the cycle
  of visited pairs. Close each resulting directed path to a
  cycle, including singletons, giving a permutation $\sigma_j$.
  With $\tau_j$ the prescribed order on **all** the visits,
  $\sigma_j\tau_j^{-1}$ is one cycle.

The partition can depend on the deletion. For just one order
closing up after deletion gives back $\sigma$. With several
orders the restriction to all visits matters. For instance a
part consisting of two disjoint exchanges works for its order
exactly when their endpoints interlace. Indeed the first
transposition splits the inverse order into two cycles, and
the second must join them.

## The form for an order

Use the [compatible connection calculation](Tree-Frequencies.md#a-common-zero-on-the-time-simplices)
on the time simplex for the visits $X_i$, $0\le i<l$.
Cut the prescribed order anywhere to obtain a linear order.
Write $K_{ij}=1$ if the pair of $X_i$ precedes that of $X_j$,
$-1$ for the reverse comparison and zero on the diagonal.
With $u_i=t_{i+1}-t_i$ take
$$
       \alpha=\sum_i u_i\,dt_i+
                 \tfrac12\sum_{i<j} K_{ij}(u_i\,du_j-u_j\,du_i).
$$
The correction respects rotation since the coefficients are
skew and ignore complementation. It is horizontal, invariant
under translation and compatible with deletion of a visit of
duration zero. Write $Q$ for the matrix of $d\alpha$ on
the $l$ time coordinates. It kills the all-ones vector.

Let $S$ be the analogous sign matrix for the traversal order
$0,\ldots,l-1$. On duration differentials of sum zero the
curvature has matrix
$$
                                  K-S,                          \tag{2}
$$
since $dt_i=dt_0+\sum_{j<i}du_j$. On this hyperplane neither
matrix depends on its cut. Moving a first entry to the end
adds a matrix of the form $v\mathbf1^\top-\mathbf1 v^\top$.

## The integral calculation on a part

Index an exchange by its arrival time, so time zero
represents the closing exchange. For **every** proper
subset $F$ of the exchanges let $\rho$ be the successor
on each of its path components after closing it up.
Then
$$
   \operatorname{nullity} Q[F]=\#\operatorname{cycles}(\rho\tau^{-1})-1.
                                                                    \tag{3}
$$
If $|F|=2a$ then
$$
       |\operatorname{Pf}Q[F]|=
       2^a [\,\rho\tau^{-1}\text{ is one cycle}\,].             \tag{4}
$$

In fact varying just the times of $F$ parametrizes the integer
lattice $W$ of duration changes of sum zero on each component.
Each time change adds to one adjacent duration and subtracts
from the other. These edge differences on each path give a
basis. The dual lattice to $W$ is the lattice of integer
potentials modulo constants on each component. Write
$(D_\pi a)_i=a_{\pi i}-a_i$. For $x\in W$ solve
$$
                           D_\rho a=x=D_\tau b .
$$
These equations admit integral solutions, by partial sums.
On $W$ the matrix $(K-S)/2$ acting on $x$ represents $a-b$
in the dual lattice. Indeed within each traversal component
$Sx$ has entries $-2a_i-x_i$ up to a constant. Cut at a
missing exchange, so other components contribute zero.
Likewise $Kx$ has entries $-2b_i-x_i$ up to a global constant.

In the kernel one can take $a=b$, which requires
$b_{\rho i}=b_{\tau i}$ for all $i$. Such potentials $b$
are constant on cycles of $\rho\tau^{-1}$ and give distinct
$x$ modulo just the global constants, proving (3).
When there is one cycle the half form maps onto the full
dual lattice. For any prescribed potential $y$, solve
$$
                  b_{\tau i}-b_{\rho i}=(D_\rho y)_i .
$$
This is an integral difference equation around one cycle,
with right hand side of sum zero. Then $a=b+y$ gives the
requested image. Thus the half form is unimodular, proving
(4) by squaring the Pfaffian. This also covers $F$ empty.

## Mixing orders and signs

Use the time-coordinate matrix $Q_j$ just constructed for
each order and the [matrix of sign changes](Tree-Pfaffians.md#a-pfaffian-identity-for-labeled-vertices)
for each signing. For any deletion $a$, with $\mu$ the
[normalized signed tree measure](Tree-Retractions.md#a-uniform-projection-to-geodesics),
$$
       \mathbb E_\mu\!\left[(-1)^{a+k}
          \operatorname{Pf}\!\left(\sum_j z_j Q_j^{\hat a}\right)
                      \right]=\left(\sum_j z_j\right)^k.         \tag{5}
$$
Indeed for weights of sum one the corresponding combination
of connections is again a compatible connection, so the
curvature integral is unchanged. Homogeneity gives (5).
The signed Pfaffian inside is independent of $a$ on each
path by the common zero row sums.

Extract the coefficient of $\prod z_j^{r_j}$. Its average
is $k!/\prod r_j!$, so some path has nonzero coefficient
for every deletion. Grouping perfect matchings by the parts
assigned to each label gives a signed sum of products of
the part Pfaffians. By (4) and the scalar sign calculation
each nonzero term gives the required partition.

In fact if $b$ is the sum of the order quotas, each product
has absolute value at most $2^b4^{k-b}$. There are at most
$(2k)!/\prod(2r_j)!$ partitions for a fixed deletion and
[each path has absolute mass at most](Tree-Pfaffians.md#extracting-simultaneous-assignments)
$1/(2l!4^k)$. Thus the number of admissible paths is at least
$$
               2l!\,2^b\,\frac{k!}{(2k)!}
                              \prod_j\frac{(2r_j)!}{r_j!} .
$$
Taking a single order proves the first count.

The existence argument by itself is still a consequence of
cyclic deletion. For a one-change theorem the next issue is
to impose the geometry of the surviving exchanges, especially
[the common point in the odd gaps](Tree-Star-Visits.md#the-law-on-actual-sets).

## Replay

Run `python3 -B tree_orders.py` in this directory. It checks
(3) and (4) by recursive Pfaffian expansion on every proper
subset for every circular order through seven visits.

| Visits | Orders | Subsets with order | Nonsingular |
|---:|---:|---:|---:|
| 3 | 2 | 14 | 5 |
| 5 | 24 | 744 | 164 |
| 7 | 720 | 91,440 | 14,916 |
