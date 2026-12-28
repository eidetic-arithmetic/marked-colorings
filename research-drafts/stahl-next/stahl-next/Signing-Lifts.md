# Lifting a common minimum of signed cuts

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Signing costs](Signing-Costs.md#three-is-the-strict-threshold) · [Comparison graphs](Signing-Costs.md#comparisons-can-be-made-on-any-pairs)

## A graph operation with free choice of endpoints

Take any finite weighted graph on $V$ with each edge asking for agreement or disagreement, and let $R>0$ be the minimum payment for violated requests. Weights are nonnegative. Write $P_s(E')$ for the payment of an assignment $s$ on a list of edges $E'$. Fix a minimizing assignment $s$.

Construct a new signed graph with vertices $v^+,v^-$ over each $v$. Put two agreement edges of half the old weight over each old edge. Use matching superscripts for an old agreement and opposite superscripts for an old disagreement. Also put a disagreement of weight $\mu_v$ between the two vertices over $v$. Obtain $\mu$ by allocating the weight of each old edge paid by $s$ to its two endpoints, splitting in any proportion, including entirely to one end. In particular $\sum\mu_v=R$.

**The new minimum is exactly $R$.** It is attained by both constant assignments. It is also attained by taking any old minimizer on the plus vertices and its negation on the minus vertices.

Indeed let $U$ be the set of vertices over which the two new bits differ. On the two agreement edges over an edge internal to $U$ the new assignment pays exactly the old payment on the plus bits. Over a boundary edge it pays half the weight. This gives a lower bound
$$
  \phi(U)=\min_z P_z(E[U])+\tfrac12 w(\delta U)
$$
on the payment over old edges. Keep $s$ outside $U$ and take a minimizing assignment inside $U$, reversing it with probability one half. The expected old payment is $\phi(U)+P_s(E[V\setminus U])\ge R$. Thus $\phi(U)$ is at least the entire weight paid by $s$ on edges touching $U$, and in particular at least $\mu(U)$. Adding the new disagreements over $V\setminus U$ proves the lower bound. The two kinds of equality follow by substitution.

## Adding two points

Let $M$ have $2a$ points, $a\ge2$, add $x,y$ and put $m=a+1$. Take one representative $A_v$ per complementary pair of $a$-sets on $M$ and a feasible old system of Johnson edge weights with all point costs equal to the minimum $R$. On an old agreement edge the representatives are adjacent. On an old disagreement edge one is adjacent to the complement of the other. Replace $v^+,v^-$ by
$$
                      A_v+x,\qquad (M\setminus A_v)+x .
$$
The new agreement edges are actual Johnson edges, and the disagreement at $v$ compares $A_v+x$ to $A_v+y$. Every old point column has opposite bits over each $v$ and minimizes by the graph operation. The two new columns are constant and minimize too. This proves feasibility on the enlarged layer, whether or not the other middle sets are used.

Write $c(A)=h(A+x)$ on the old layer, $\bar A=M\setminus A$, and let
$$
 D=\{v:c(A_v)=c(\bar A_v)\},\qquad O=V\setminus D.
$$
Thus $D$ records exactly the exchanges $x\leftrightarrow y$ where the new signing changes. Write $b_v=c(A_v)$. Orient the choice of endpoints so that a paid old edge charges $D$ only when both its ends belong to $D$. The new cost gives
$$
 R\,\tau(h)\ \le\
 P_b(E[O])+\sum_{vw\in E[D]}w_{vw}[b_v\ne b_w]
       +\tfrac12w(\delta D)+\min_{s\text{ minimizing}}P_s(E[D]).       \tag{1}
$$
Indeed the first three terms are the exact contributions of the lifted agreement edges. At each old edge exactly two of the $2a$ point assignments pay, so the last term is at most $w(E[D])/a$.

When $D$ is empty, $c$ is antipodal and $\tau(h)\le\tau(c)$ by taking an old optimum. For arbitrary $D$ there is a second exact reading. Complete $b$ on $O$ to an old signing $f$ at random by assigning each bit on $D$ independently and uniformly. The expected old cost on edges touching $D$ is half their weight. Thus the first three terms in (1) equal
$$
        \mathbb E P_f(E)+\sum_{vw\in E[D]}w_{vw}([b_v\ne b_w]-1/2).
$$
The additional term in (1) is the cost of the best eligible assignment on the edges internal to $D$, so both effects of the even readings are confined to these edges.

## A single copy chosen by a minimizing assignment

Another lift uses any one minimizing assignment $s$. Replace $A_v$ by $L_v=A_v+x$ or $A_v+y$ according to $s_v$, and keep the original requests. The old point columns are unchanged and the two new columns are $s$ and its opposite. Thus this is a comparison graph with the same minimum. Use the complement of $L_w$ for the second endpoint when disagreement was requested on $vw$. The two endpoint sets have Johnson distance one plus the indicator that $s$ pays the old edge.

Write $h_s(v)=h(L_v)$. The geodesic cost of a lifted edge is its old request payment under $h_s$, plus two only if the distance is two, the endpoint signs agree, and **all four** intermediate sets have the other sign. In fact two distance-two sets have four common neighbors, and a two-step path with opposite signs at its ends changes exactly once. Denote the set of these exceptional edges by $F_s$. We obtain
$$
                     R\,\tau(h)\le P_{h_s}(E)+2w(F_s).                \tag{2}
$$
For example, taking $s$ to be a point function indexed by $p\in M$, we may choose $x$ whenever $p$ is present. The resulting old signing $f_p(A)=h(A+x)$ for $p\in A$ and $f_p(A)=h(A+y)$ otherwise is antipodal and independent of the old weights. Choosing an optimum for $f_p$ gives $\tau(h)\le\tau(f_p)+2w(F_s)/R$. The only possible exceptional edges exchange $p$ and some other old point $q$. They require the two opposite pairs of points used by the endpoints inside $\{p,q,x,y\}$ to be one color and the four other pairs the other color, with the common core fixed. In particular $\tau(h)\le\tau(f_p)$ when there is no such four-point configuration for this choice of $p,x,y$.

### Averaging opposite lifts

Let $H$ denote the sum of the first three terms of (1). Unwrap an old edge as an actual exchange $A,B$ and suppose both ends are in $D$. Write $\Delta_e=[c(A)\ne c(B)]$ and
$$
                   \eta_e=[h(A\cup B)\ne h((A\cap B)+x+y)].
$$
These readings are independent of the choice between the two complementary forms of the exchange. For any old minimizer $s$,
$$
 R\,\tau(h)\ \le\ H+
       \sum_{e\text{ paid by }s,\ e\in E[D]}
          w_e(1-\Delta_e-\Delta_e\eta_e).                           \tag{3}
$$
Indeed average the single-copy lifts for $s$ and its global reversal. Unpaid edges give the corresponding terms of $H$. On a paid edge one compares $A+x$ to $B+y$ and $A+y$ to $B+x$. With an endpoint outside $D$, the unchanged vertical colors supply a two-step route of the endpoint cost and the average again agrees with $H$.

For both ends in $D$ and $\Delta_e=0$, each comparison changes color once. For $\Delta_e=1$, the two comparisons have monochromatic endpoint pairs, of opposite colors. Each has four possible intermediates. The two in the ordinary square have the other color, and the remaining two are $A\cup B$ and $(A\cap B)+x+y$, common to both comparisons. The mean cost is therefore $1-\eta_e$. Subtracting the contribution $\Delta_e$ already in $H$ proves (3).

## Combining systems on two disjoint blocks

Let $M,N$ have $2a,2b$ points, and take representatives $A_i,B_j$ of the respective complementary pairs of half-size sets. On each fixed $j$ choose any feasible weighted signed graph $G_j$ of exchanges on the first block, and on each fixed $i$ an analogous graph $K_i$ on the second. Feasible here means every point assignment attains the graph minimum. An empty graph of minimum zero may also be used.

Allocate the payments of one minimizer of each graph to its vertices as above. It is enough, more generally, to use any nonnegative vertex loads of total equal to the minimum and bounded on each subset by its $\phi$. Require the loads at the cell $ij$ supplied by the two graphs to coincide, calling them $\lambda_{ij}$. Write $L=\sum_{ij}\lambda_{ij}>0$. For instance, with fixed graphs of minimum one on the two blocks and vertex loads $u_i,v_j$, scale their copies by $v_j,u_i$ respectively. This realizes $\lambda_{ij}=u_i v_j$.

Lift every edge of $G_j$ in its two complementary forms on the first block, with $B_j$ adjoined to both ends and half the weight on each copy. Do the same for $K_i$ with $A_i$ adjoined. The resulting projective edge system on the whole ground has **minimum $L$ attained by every point**.

In fact, any antipodal signing reads each cell on $A_i\cup B_j$ and $(M\setminus A_i)\cup B_j$. If these values differ, the cell is charged by the first block via the $\phi$ argument for $G_j$. Otherwise $A_i\cup B_j$ and $A_i\cup(N\setminus B_j)$ differ by antipodality, and the second block charges the cell via $K_i$. These alternatives partition the cells. Thus every signing pays at least $L$. A point of the first block pays precisely the minimum of each $G_j$ and zero on all $K_i$, with the reverse statement for the other block.

For a target signing, use its actual changes on these lifted edges, dividing by $L$. The systems on the two blocks may depend on the opposite representatives and need agree only on the vertex loads. The proof also permits comparison graphs on arbitrary pairs in each block by replacing their lifted comparisons by shortest paths afterward.

## Three contractions of a common set of points

Fix a triple $T$ in the new ground. Replace it by a dummy point $t$ for the old ground. For each $i\in T$ contract a target signing to the old layer via
$$
  f_i(V+t)=h(V\cup(T-i)),\qquad f_i(W)=h(W+i)\quad(t\notin W).
$$
Each $f_i$ is antipodal. Take any one old feasible system $w$ of minimum $R$. Edges exchanging $t$ have total weight $R$. Each such edge has a form $V+t,V+q$ with $q$ outside $T$, and it is exceptional for role $i$ precisely when, on the six pairs of $T+q$ added to $V$, the two pairs $T-i$ and $\{i,q\}$ have one color and the four other pairs have the opposite color. (The complementary form gives exactly the same predicate.) Call this event $F_i$.

The three $F_i$ are disjoint, and on their union **none** of the three $f_j$ changes. Each formula is a single-copy lift with the dummy point as the old minimizer. Consequently
$$
 R\tau(h)\le \min_{i\in T}\{P_{f_i}(E)+2w(F_i)\},\qquad
 \sum_{i\in T}[\tau(h)-P_{f_i}(E)/R]_+\le 2w(\cup_i F_i)/R\le2.
$$
In particular, if any two contracted signings admit simultaneous cost below four in sum, or all three below seven in sum, then $\tau(h)<3$. Under $\tau(h)\ge3$, every old system having cost one after normalization for $f_i$ puts **all** the weight of the $t$-exchanges in $F_i$, and both other signings have cost at least three on that same old system, entirely on edges avoiding $t$.
