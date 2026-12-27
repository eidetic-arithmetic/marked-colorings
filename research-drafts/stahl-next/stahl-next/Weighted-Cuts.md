# How to test a cut without finding a path

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The linear alternative

Use the [binary cut](Cut-Paths.md#a-question-on-the-boolean-lattice)
at $n>2k$. Keep just the edges $e=(B,A)$ with $A=B+i$,
$B$ low, $A$ high, and $k\le |B|< n-k$. Write $i(e)=i$.
Let $f$ run over the indicators of maximal intersecting
families on the full Boolean lattice. Equivalently they are
increasing and satisfy $f(A)+f(A^c)=1$. Write
$D_ef=f(A)-f(B)$.

**Exactly one** of the following holds for this cut.

1. There is a probability distribution $p$ on the $k$-sets
   and a nonnegative measure $w$ of total mass $k$ on the
   kept edges such that
   $$
      \sum_S p_S f(S)\ \le\ \sum_e w_e D_e f
           \qquad\text{for every } f.                           \tag{1}
   $$
2. There is a nonnegative rational linear combination $G$
   of the indicators with $G(S)\ge k$ on every $k$-set
   and $D_eG<1$ on **every** kept edge.

Thus one way to prove the marked formula would be to exclude
a fractional assignment for which every kept edge introduces
less than one unit of new names, at uniform demand $k$. There
is no upper bound on the total number of names in this test.

Indeed minimize $t$ in the second assertion with $D_eG\le t$.
Unit stars give $t=1$. The dual maximizes $k\sum p_S$ under
(1), with $p,w$ nonnegative and $\sum w_e=1$. The edge set
is nonempty by taking a chain between the boundary levels.
Finite linear programming duality and rescaling give the
alternative, including rationality by rational coefficients.
This uses the same common-choice separation as
[AU1](../../arithmetic-to-physics/continuation-selected-renormalization/Autonomy.md#au1-one-test-for-all-demands-on-a-physical-transition).
Here the inequalities concern *all* intersecting families
at once.

Every [successful path](Cut-Paths.md#an-integer-inequality-on-every-path)
gives (1). Place $p$ on its first set and count the deleted
edges in $w$, forgetting traversal direction. Each $f$ present
at the start is absent at the end and must drop somewhere.
A measure satisfying (1) need not be presented by paths.

## The point weights and a loss bound

Testing (1) with the point stars and summing gives equality
in every one of those tests. Thus
$$
                \sum_{S\ni i} p_S=\sum_{e:i(e)=i} w_e
                       \qquad (i\in[n]).                         \tag{2}
$$
Suppose $U-2r-1$ names serve the demands $u(S)-r$ except
for losses $\ell(S)$, using the notation of
[the path inequality](Cut-Paths.md#an-integer-inequality-on-every-path).
Extend to maximal families and choose the cut there from
$F(A)=u(A)-|P(A)|$, still prescribing low and high on
the two boundary levels even at losses. Set $\ell$ to zero
on other levels.

**For every certificate** (1) on this cut,
$$
     k-r\ \le\ \sum_S p_S\ell(S)
                  +\sum_{e=(B,A)} w_e\big(\ell(B)+\ell(A^c)\big). \tag{3}
$$
In fact $F(B)\le r+\ell(B)$ and $F(A)\ge r+1-\ell(A^c)$.
Thus at most $u_i-1+\ell(B)+\ell(A^c)$ names enter on this
edge. Sum (1) over the names, insert the demands at $S$
and this upper bound on the right, and cancel all point
weights by (2). In particular a zero-loss saving must give
alternative 2 for its cut.

As a check, for $n=2k+1$ average the paths over all permutations.
Both boundary terms in (3) contribute, giving
$\sum_S\ell(S)\ge (k-r)\binom{2k+1}k/(2k+1)$,
the Erdős–Ko–Rado bound.

## A shadow test on two extra points

Let $n=2k+2$ and $\mathcal H$ be the high $(k+1)$-sets,
one of each complementary pair. For a family $\mathcal G$
of $k$-sets let $\nabla\mathcal G$ be the members of
$\mathcal H$ containing at least one of its sets.

The following is a test just on the two layers. Take
nonnegative $a$ on the $k$-sets of total mass $k+1$ and
$b$ on $\mathcal H$ of total mass $k$. Require
$$
               a(\mathcal G)\le b(\nabla\mathcal G)
               \qquad(\mathcal G\text{ intersecting}).           \tag{4}
$$
As before, all point incidences then balance, since the
total over point stars on both sides is $k(k+1)$. For the
cut of an actual cover as above, (4) implies
$$
                          \sum_S a_S\ell(S)\ge k-r.              \tag{5}
$$
Indeed for each name use (4) on the sites it serves. Each
appearance in the shadow requires the name in the extended
palette of the larger set. Sum, using $u(S)-r-\ell(S)$ on
the left and $u(A)-r-1$ on the right.

Every certificate (1) gives (4). Complement and reverse all
kept edges above the middle layer, preserving every $D_e f$.
Now put $a_S=p_S+\sum_{e=(S,A)}w_e$ and $b_A=\sum_{e=(S,A)}w_e$.
For any nonempty intersecting $\mathcal G$ extend its up-set
to a maximal family, first inserting the complement of every
$A\in\mathcal H\setminus\nabla\mathcal G$. Those complements
meet every member of $\mathcal G$, and they meet each other
by the choice of $\mathcal H$. The resulting indicator on
$\mathcal H$ is exactly $\mathbf1_{\nabla\mathcal G}$.
Rearranging (1) gives (4).

Conversely (4) gives (1) with $p=a/(k+1)$. For each point
$i$, apply fractional Hall on the star at $i$, from its
$k$-sets to its members of $\mathcal H$, along inclusion.
Every subfamily is intersecting, so (4) gives all the Hall
inequalities. The total masses agree by the point balance.
Take the sum of these flows divided by $k+1$ as $w$. Its
outflow at $S$ is $ka_S/(k+1)$ and its inflow at $A$ is
$b_A$. For any $f$ apply (4) on the $k$-sets where $f=1$.
The shadow is contained in the ones at the next level, giving
(1) with these $p,w$. In particular one may impose this
proportional outflow without changing which cuts pass.

A separate dual description of (4) needs **no extensions**.
At all $k$-sets put palettes of common mass $k$ made from
nonnegative rational weights on intersecting classes.
Measure the union of palettes at the $k$-subsets of $A$ by
counting each class only once. Then (4) is feasible exactly
when for every such assignment some $A\in\mathcal H$ has
union mass at least $k+1$. Minimize the maximum union mass
subject to demands at least $k$ and use finite linear
programming duality as above. The point stars achieve $k+1$.
One can trim any excess to exact demands by splitting weights
and deleting memberships, never increasing a union.

## Paths and saturation

Take a sequence $S_0,\ldots,S_k$ of $k$-sets from a set to
a disjoint set by $k$ exchanges, such that every
$A_i=S_{i-1}\cup S_i$ is in $\mathcal H$. Give the sites and
unions unit masses in (4). A class hits a proper subset of
the sites. Assign its sites to distinct incident edges by
directing the path toward any unhit site, proving (4).
Conversely the path of unions has length $k-1$ in the
Johnson graph and is monochromatic. A high geodesic of
length $k-1$ there gives such a sequence. Consecutive
intersections are the inner sites. Of the two points present
throughout, omit a different one at each end. Thus the path
version is exactly the [antipodal question](Cut-Paths.md#relation-to-instability-in-consensus).

At the fractional optimum every such path forces equality
in every one of its union bounds. A class of positive mass
meets a set of path sites whose **complement is a nonempty
interval**. Indeed a proper subset of the vertices of a
path has exactly as many incident edges as vertices in the
subset if and only if its complement is a nonempty interval.
This follows by subtracting the edges induced on the
complement. The same test applies to an actual cover if
(5) is tight on this path. This common restriction can be
used across different paths even when their internal
weight assignments are unknown.
