# Signed sums of circular partitions for variable-length intervals

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Balanced graphs](Balanced-Row-Graphs.md#the-price-test) · [Two-spare cyclic optimum](Cyclic-Optimum.md#the-optimum-and-two-cycles-attaining-it) · [Beyond intervals](Beyond-Intervals.md)

This calculation concerns one fixed cyclic order. It gives the exact balanced-row optimum for arbitrary permitted intervals, including a nonmonotone complementary cut. The optimization allows cancellation between oppositely directed edges of different circular partitions. In the downward-closed case one partition suffices.

## The interval optimization

Let the points have cyclic order $0,1,\ldots,n-1$ with $n\ge3$. Use $i$ also for the gap just before point $i$. For distinct gaps $i,j$, the directed chord $i\to j$ denotes the cyclic interval $[i,j)$ of points. When using integer lifts take $i<j<i+n$. Suppose $\mathcal L$ is any set of permitted nonempty proper intervals containing at most one orientation of each chord. For example, take the low intervals in the band $k\le |A|\le n-k$ on $n>2k$ points.

A **balanced weighting** has nonnegative weights on $\mathcal L$, common point load $a>0$, and weight at most $a$ on every pairwise intersecting family. Write $B$ for its total weight and $d=B-2a$ for the defect. Assume one such weighting exists. This holds when all length-$k$ intervals are allowed with $n>2k$. Indeed a pairwise intersecting family of length-$k$ intervals has size at most $k$. After fixing a member starting at $0$, the other possible starts split into the disjointness pairs $i,i-k$ for $1\le i<k$.

For any odd subset $S$ of $2p+1\ge3$ gaps, list it cyclically and draw one arrow from every gap to its $p$-th successor in $S$. Call the resulting signed current $C_S$, with $(C_S)_{ij}$ the number of arrows $i\to j$ minus the number $j\to i$. Equivalently the intervals are the $p$-windows on the $2p+1$ blocks between successive gaps of $S$.

**Theorem.** Choose a probability distribution $\lambda$ on the odd subsets of gaps of size at least three. Write
$$
 c=\sum_S\lambda_S C_S.
$$
Require $c_{ij}\ge0$ for every permitted $i\to j$ and $c_{ij}=0$ when neither orientation is permitted. Let
$$
 Q=\max_{\lambda}\sum_{[i,j)\in\mathcal L}c_{ij}.
$$
Then every balanced weighting has positive defect and
$$
 \max\frac{a}{d}=\frac{Q-1}{2},\qquad
 \beta(\mathcal L)=\min\frac{B}{a}=2+\frac{2}{Q-1}.
$$
In fact the feasible currents $c$ are exactly the signed currents of balanced weightings normalized to defect one. Thus the strict test at residue $r$ is $Q>2r+1$. An equivalent dual formula is
$$
 Q=\min_{w}\max_S\sum_{i\to j\text{ drawn for }S} w_{ij},
 \quad w_{ji}=-w_{ij},\quad w_{ij}\ge1\text{ for }[i,j)\in\mathcal L.
$$
The weights on chords with neither orientation permitted are unrestricted. The dual follows by finite linear programming, using a nonnegative multiplier for each allowed-coordinate inequality and a free multiplier for each zero constraint.

The proof below gives a stronger cone identity independent of the permitted set. Its main step connects matching boundary amounts in a triangular grid. Every threshold of the matching is an ordinary flow problem. Sorting at all vertices realizes the thresholds simultaneously.

## Intersecting interval families are tested by odd majorities

It suffices to test membership functions on intervals which increase under inclusion and take opposite values on complements. Indeed an intersecting family extends to a maximal intersecting family on the Boolean lattice. This is increasing and contains exactly one of each complementary pair. Conversely such a membership function on intervals selects an intersecting family, since two disjoint intervals would put one inside the complement of the other. Set the empty interval absent and the full one present.

Every such function is majority on a unique odd subset $T$ of the points. To see this, let $f(i)$ be the largest $j$ with $i\le j\le i+n-1$ for which $[i,j)$ is absent. Then $f$ is nondecreasing and $f(i+n)=f(i)+n$. By complementation,
$$
 f(j)\ge i+n\quad\Longleftrightarrow\quad f(i)<j
 \qquad(i\le j\le i+n).
$$
The image of $f$ on the integer line is precisely its set of jump positions $\{j:f(j+1)>f(j)\}$. In fact $f(i)=j$ implies $f(j)<i+n\le f(j+1)$. Conversely, given $f(j)<x\le f(j+1)$, complement $[j,x)$ and $[j+1,x)$ to get $f(x-n)=j$.

List the jumps as $\ldots<t_a<t_{a+1}<\ldots$, with $t_{a+q}=t_a+n$. The image statement and monotonicity give $f(t_a)=t_{a+p}$ for a fixed $0\le p<q$, and $f(t_a+1)=t_{a+p+1}$. Consequently
$$
 t_{a+2p}=f(t_{a+p})<t_a+n\le f(t_{a+p}+1)=t_{a+2p+1},
$$
so $q=2p+1$. For $t_{a-1}<i\le t_a$ we have $f(i)=t_{a+p}$. Hence $[i,j)$ is absent exactly when it contains at most $p$ points of $T=\{t_a\bmod n\}$. Conversely every odd $T$ gives such a majority rule, and the jumps recover $T$. This includes one-point stars.

## The signed inequalities

A signed current is a skew matrix $c_{ij}=-c_{ji}$ with $c_{ii}=0$. It is a circulation if $\sum_j c_{ij}=0$ at each gap. For a weighting on intervals set $c_{ij}$ equal to the weight of $[i,j)$ less that of $[j,i)$. It is a circulation exactly when point loads are constant. Indeed the change of load from point $i-1$ to point $i$ is the total weight starting at gap $i$ less the total ending there.

For an odd subset $T$ of points put $\sigma_T(i,j)=+1$ on intervals absent from its majority family, and $-1$ on present intervals. For a circulation set
$$
 L_T(c)=\sum_{0\le i<j<n} c_{ij}\sigma_T(i,j),\qquad
 D(c)=\sum_{1\le i<j<n}c_{ij}.
$$
On a weighting of uniform point load $a$, $L_T$ is total weight less twice the weight in the majority family. For every singleton $T$ it equals $D(c)=B-2a$. One can see this by first taking the star at $n-1$, which gives $\sum_{0\le i<j<n}c_{ij}$, then using $\sum_jc_{0j}=0$. Thus the family bounds on a permitted nonnegative current are exactly $L_T(c)\ge D(c)$ for all odd $T$.

These inequalities have a useful rectangular form. For $0\le s\le n-1$ and any nondecreasing integer sequence
$$
 s\le f(1)\le\cdots\le f(s)\le n-1
$$
require
$$
 \sum_{1\le i\le s<j\le f(i)}c_{ij}\ge0. \tag{1}
$$
The case $s=0$ is empty. To prove equivalence, use the oriented triangles $0\to i\to j\to0$ for $1\le i<j<n$ as a basis of circulations. The coefficient of this triangle is $c_{ij}$ because it alone contributes to the corresponding nonzero-index chord. Every triangle has $D=1$. For the threshold $f$ of a majority rule, set $s=f(0)$. The sum of the three $\sigma_T$ signs is three if $i\le s<j\le f(i)$ and one otherwise. If $j\le s$ the first two intervals are absent and the last present. If $s<i$ the first interval is present and the other two absent. In the remaining case the first and last intervals are absent, so the sum is determined by $[i,j)$. It follows that $L_T-D$ is twice the left side of (1).

Every displayed sequence occurs. Indeed for $1\le i\le s$ the interval $[i,n)$ is present, so $f(i)\le n-1$. The data $s,f(1),\ldots,f(s)$ determine all ascending chords and by complementation all chords. When $i>s$ the entire interval $[i,n)$ is absent. Thus the map from odd subsets to the data is injective. Both sets have size $2^{n-1}$ since the number of possible sequences at $s$ is $\binom{n-1}{s}$.

## The cone identity

**Lemma.** A circulation $c$ satisfies (1) if and only if
$$
 c=\sum_{S}\mu_S C_S,\qquad \mu_S\ge0.
 \tag{2}
$$
In this representation $D(c)=\sum_S\mu_S$.

One direction follows from the circular windows. The $2p+1$ intervals of $C_S$ have common point load $p$ and defect one. In the cyclic list obtained by advancing starts by $p$ blocks, consecutive intervals are disjoint. Since $\gcd(p,2p+1)=1$ this is a single cycle, so every intersecting family contains at most $p$ intervals. This gives (1) for every $C_S$.

For the converse use the triangular grid with vertices $(i,j)$ for $0\le i<j<n$. Define
$$
 v_{ij}=\sum_{i\le a<j}c_{aj},\qquad
 h_{ij}=\sum_{i<b<j}c_{ib}.
$$
Allow $v_{jj}=0$ and $h_{i,n}$ by the same formulas. At $(i,j)$ the eastward input has amount $v_{ij}$ and the northward input has amount $h_{ij}$. The eastward and northward outputs are $v_{i+1,j}$ and $h_{i,j+1}$ respectively. The flow balances because
$$
 v_{ij}-v_{i+1,j}=c_{ij}=h_{i,j+1}-h_{ij}. \tag{3}
$$
The left boundary source at $(0,j)$ has amount $v_{0j}$ and the top exit at $(j,n)$ has amount $h_{j,n}=v_{0j}$ by circulation. Also $h_{0,n}=0$, and the diagonal boundary carries zero. The total input is $D(c)$.

Every amount is nonnegative. For $v_{ij}$ with $i\ge1$ use (1) at $s=j-1$, taking $f(a)=j-1$ until $a=i$ and $f(a)=j$ thereafter. For $h_{ij}$ with $i\ge1$ use $s=i$ and extend only the last row to $j-1$. This includes $h_{i,n}$. For the remaining amounts use $v_{0j}=h_{j,n}$ and
$$
 h_{0j}=\sum_{1\le a<j\le b<n}c_{ab},
$$
by circulation on $\{1,\ldots,j-1\}$. The latter sum is (1) at $s=j-1$ with all row ends $n-1$.

We will route all these edge amounts so the material from source $j$ reaches exit $j$. First solve the individual threshold problems, then combine them by sorting.

### Routing one initial segment

Fix $1\le t<n-1$. The total from sources with indices at most $t$ is
$$
 D_t=\sum_{j=1}^t v_{0j}
     =\sum_{i=0}^t h_{i,t+1}
     =\sum_{i=0}^t h_{i,n}.
$$
Indeed the flow up to height $t$ comes entirely from those sources, and the last equality follows from matching boundary amounts. It must go north through the rectangle
$$
 0\le i\le t,\qquad t+1\le j\le n-1
$$
to fill all the exits of indices at most $t$. Use the original amounts as edge capacities in this rectangle, with bottom incoming capacities $h_{i,t+1}$ and top outgoing capacities $h_{i,n}$. It suffices to route $D_t$ from bottom to top. There are no other inputs or outputs in this auxiliary flow problem.

Here are full details of its cut bound. Regard the rectangle vertices as unit cells indexed by $(i,j)$ with lower left corner $(i,j)$. The dual grid has columns $0,\ldots,t+1$ and heights $t+1,\ldots,n$. Give a dual east step $(i,j)\to(i+1,j)$ cost $h_{ij}$, a south step $(i,j+1)\to(i,j)$ cost $v_{ij}$ on internal columns, and north and west steps cost zero. A bottom-to-top cut has capacity at least the cost of some dual walk from $(0,t+1)$ to $(t+1,n)$. To see this, color cells by the two sides of the cut, adjoining a bottom row on the source side and a top row on the sink side. Orient every separating segment with the source side to its right. Its cost is the capacity of the crossed primal edge when that edge points out of the source side, and zero otherwise. At interior dual vertices incoming and outgoing segments balance. On the left boundary there is one more segment starting than ending, and on the right boundary one more ending than starting, by the fixed bottom and top colors. Decomposing these segments into directed paths and cycles gives a left-to-right path. Extend it upward for free at the two ends. Vertical steps along the two outer boundaries are needed only in this upward direction.

The costs are positive drops of the potential
$$
 Z(i,j)=\sum_{i\le a<b<j}c_{ab}.
$$
In fact east decreases $Z$ by $h_{ij}$ and north increases it by $v_{ij}$, with the same formulas on the boundaries where needed. Any such dual walk can be made northeast without increasing cost. Take its last backward step, west or south. In the west case the following steps up to the first return to the old column are north steps followed by one east step. Replace this portion, including the west step, by north steps at the old column, at zero cost. In the south case the following steps up to the first return to the old height are east steps followed by one north step. Replace the portion by east steps at the old height. Those steps cost exactly the net drop in $Z$, which is at most the original cost. A return always occurs since the destination is the upper right corner. Repeat.

A northeast walk has east steps at nondecreasing heights $g(0),\ldots,g(t)$ between $t+1$ and $n$. Its cost less $D_t$ is
$$
 \sum_{i=0}^t\big(h_{i,g(i)}-h_{i,t+1}\big)
   =\sum_{0\le i\le t,\ t<j<g(i)} c_{ij}.
$$
Put $s=g(0)-1$. Circulation on $\{t+1,\ldots,s\}$ gives
$$
 \sum_{0\le i\le t,\ t<j\le s}c_{ij}
   =\sum_{t<i\le s,\ s<j<n}c_{ij}.
$$
So the excess cost is exactly (1) at $s$ with $f(i)=g(i)-1$ for $1\le i\le t$ and $f(i)=n-1$ for $t<i\le s$. It is nonnegative. Max-flow/min-cut proves the required routing.

This routes the whole prefix alone. Subtract this flow from the original edge amounts, including the already fixed part below the rectangle. The remainder is a nonnegative flow from the remaining sources to the remaining exits and can be routed arbitrarily. We have a routing of all amounts with this particular prefix matched to its exits. The case $t=n-1$ is automatic.

### One sorting rule realizes all prefixes

Label material by its source index. At every vertex combine the two incoming amounts and send the smallest available labels north until the prescribed north output is full. Send the rest east. Amounts may be split. Process vertices bottom row first, from left to right in each row.

For a fixed $t$ call labels at most $t$ marked. The processed part of the grid has a frontier from upper left to lower right, initially the list of source edges from the top down, finally the list of exits from the left to the right. Equivalently embed the triangle in a square with zero amounts below the diagonal. Processing a cell replaces two consecutive input edges on the frontier by two consecutive output edges, north output first. Their combined length is unchanged by (3), using edge amounts as lengths. Zero lengths may be ignored.

On every frontier prefix **ending at an edge boundary**, the sorting rule has at least as much marked material as any other routing with the same edge amounts and source labels. This holds initially. At the replacement of two edges, only one new prefix value is needed. If the marked totals up to the start and the end of the replaced portion are $u$ and $v$, and the north output length is $b$, the new prefix total under sorting is $\min(u+b,v)$. Any other routing is bounded by the same expression in its own two totals. The expression increases in both arguments, proving the claim by induction.

At the final frontier compare with the routing already found for this $t$. It fills the first $t$ exits with marked material, so sorting does too. Since the sorting rule is independent of $t$, all these equalities hold together. Every label $j$ therefore reaches exactly exit $j$.

### Recovering the circular partitions

Decompose the sorted material into paths, each from $(0,t)$ to $(t,n)$ for some $t$, including an incoming east edge at the source and an outgoing north edge at the top. This is ordinary path decomposition for each label on an acyclic grid. At each vertex the mass of east-to-north turns less the mass of north-to-east turns is $c_{ij}$ by (3).

For a single path write its east-to-north turns as $(i_a,j_a)$, $0\le a\le p$. The intervening north-to-east turns are $(i_a,j_{a+1})$ for $0\le a<p$. The coordinates satisfy
$$
 0\le i_0<\cdots<i_p=t=j_0<j_1<\cdots<j_p<n.
$$
In particular $p\ge1$ because the path never turns on the diagonal. On the ordered gap set
$$
 S=\{i_0,\ldots,i_p=j_0,j_1,\ldots,j_p\}
$$
the positive turns give arrows $i_a\to j_a$ and the negative turns arrows $j_{a+1}\to i_a$. These are exactly the $p$-th-successor arrows. Thus the path contributes its mass times $C_S$. Summing over paths proves (2), with total mass $D(c)$.

## Proof of the optimization theorem

For a balanced weighting, (1) holds and the lemma gives $d=D(c)\ge0$. If $d=0$, the lemma forces $c=0$. Since the permitted set has no opposite pairs, all weights then vanish, a contradiction. Divide by $d$ to obtain a probability distribution in the theorem.

Conversely every feasible probability distribution gives a circulation obeying (1) with $D(c)=1$. The orientation and zero constraints give nonnegative weights on the permitted intervals alone. They have constant point load and the majority inequalities give the bound on every intersecting family. The load is positive because $D(c)=1$ and all permitted intervals are nonempty. For such normalized weights $B=2a+1$, so maximizing $B$ gives the stated two formulas. The programs are finite and rational, hence attained optima admit rational weights. Clearing denominators gives the repeated-row graph formulation.

This proof allows a polynomial-size formulation as well. Replace the mixture of circular partitions by a nonnegative northeast grid flow for each $t$, restricted to paths from $(0,t)$ to $(t,n)$, and require the sum of all source amounts to be one. Recover the signed current from the aggregate eastward input less eastward output at each node, then impose the orientation and zero constraints. There are $O(n^3)$ variables and constraints. The path-to-partition calculation proves exactness without any sorting in this direction.

## Downward-closed cuts and two spare points

Suppose a complementary cut is defined on **all** intervals, with the empty interval low and full interval high. Let every length at most $k$ be low, every length at least $n-k$ high, and suppose low intervals are closed under taking subintervals. Use only the low intervals of the band $k\le |A|\le n-k$ in the optimization. Apply the majority description to high membership. There is an odd set $T$ of size $2p+1$ such that low intervals contain at most $p$ of its points. Every balanced weighting therefore satisfies $(2p+1)a\le pB$, or $a\le pd$.

Equality is attained by the single partition on the gaps indexed by $T$. Its intervals are $[t_a,t_{a+p})=[t_a,f(t_a))$, the largest low intervals from those starts. Their lengths are at least $k$ and less than $n-k$. Thus $Q=2p+1$ and $\beta=2+1/p$.

For $n=2m=2k+2$ every interval cut in the question is downward-closed after the prescribed outer levels are included. If $h_i$ indicates high on $[i,i+m)$, then $f(i)=i+m-h_i$. Its jumps occur at all points except the low-to-high transitions $h_i=0,h_{i+1}=1$. If $g$ is the number of changes in a half turn, there are exactly $g$ such transitions around the full order. Hence $|T|=2m-g$ and $p=m-(g+1)/2$. In particular $g=3$ gives exactly the threshold $p=k-1$ and one defect-one partition already attains it.

## Strict certificates through four spare points

Let $n=2k+h$ with $1\le h\le4$, and allow all low intervals of the band. At $r=k-1$, the strict test is equivalent to **one** circular partition of this order into $2p+1$ nonempty blocks with $p\ge k$ and every $p$-window low. This applies without downward closure.

In fact put $w_{ij}=1$ on low intervals and $-1$ on high intervals, taking any skew choice of signs off the band. If $Q>2k-1$, the dual formula gives a subset of $2p+1$ gaps with sum at least $2k+1$. Hence $p\ge k$. Every $p$-window on it and its complement have length at least $k$, so all these comparisons are in the band. If $p=k$ every arrow is allowed. The only other possibility is $p=k+1$, with at most one gap missing and at most one high arrow.

Index the chosen gaps from 0 to $2p$ in order. If there is a high arrow, rotate it to $0\to p$. Delete either $0,p$ or $p,2p$. The $(p-1)$-successor arrows on the remaining gaps retain all old arrows not incident to a deleted vertex and add one new arrow, respectively $p+1\to2p$ or $0\to p-1$. These replacement intervals are disjoint and use $k$ old blocks each. At least one avoids the possible double block, so has length exactly $k$ and is low. This proves the forward implication. The reverse follows from the circular construction.

For wider bands the signed optimization is still exact. The argument above does not decide in general when cancellation improves on the best single permitted partition. Moreover the [failure beyond intervals](Beyond-Intervals.md#an-obstruction-in-every-rank) concerns even mixtures using many cyclic orders.
