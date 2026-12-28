# Which graphs can certify all the marked demands at once?

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Path criterion](Cut-Paths.md#an-integer-inequality-on-every-path) · [Weighted cuts](Weighted-Cuts.md#the-linear-alternative) · [Quotient by point stars](Star-Quotient.md#one-optimization-for-every-fold-in-a-residue)

For a fixed cut we characterize exactly what can be proved by nonnegative linear combinations of the lower demands. The resulting graphs can be reduced to finitely many underlying graphs at each fixed defect. In a subdivision of one of them, the long parts of the proof are **independent exchange problems once the branch sets have been chosen together**. Defect one is a circular partition. Defect two uses six paths on four branch sets. An explicit construction of the branch sets for every cut remains open.

## The price test

Write $N=[n]$, $n>2k$, $1\le r<k$. In the band $k\le |A|\le n-k$, choose one of each complementary pair to be low, including every $k$-set. Write $\mathcal L$ for the low sets. All its members are nonempty proper sets. A saving at demand $u(S)-r$ on $k$-sets with positive integer point weights $u_i$ would give a cut and increasing self-dual palettes $P$ on the whole Boolean lattice with
$$
   |P(N)|=U-2r-1,\qquad |P(A)|\ge u(A)-r\quad(A\in\mathcal L),
   \qquad U=u(N).
$$
Indeed extend each name to a maximal intersecting family and compare $u(A)-|P(A)|$ to $r$ as in the [path proof](Cut-Paths.md#an-integer-inequality-on-every-path). Conversely these inequalities on $\mathcal L$ include all site demands. It suffices to work at $r=k-1$ for the unrestricted question by [completion and descent](Stahl-Five.md#one-demand-suffices).

Take a graph $G$ and label every vertex $v$ by $A_v\in\mathcal L$, with disjoint labels on adjacent vertices. Repetitions at nonadjacent vertices are allowed. Put
$$
                a=\alpha(G),\qquad d=|V(G)|-2a .
$$
The defect is $d$. Require that each point belongs to **exactly** $a$ vertex labels. If
$$
                            a>rd,                                 \tag{1}
$$
this single labeled graph excludes the saving for all weights. Each name appears on an independent set of vertices, so
$$
        aU-r(2a+d)\le \sum_v |P(A_v)|\le a(U-2r-1),
$$
which contradicts (1). With errors $z(A)\ge0$ subtracted from the demands on low sets we get $\sum_v z(A_v)\ge a-rd$.

This proves the test for **any** such graph, with no criticality or regularity hypothesis. Choosing a graph specifies which disjointness constraints to use. Extra disjoint pairs are harmless.

## A linear alternative and the integrality question

For $b\ge0$ on $\mathcal L$ minimize $\sum_A b_A$ subject to
$$
  \sum_{A\ni i} b_A=1\quad(i\in N),\qquad
  b(\mathcal I)\le1\quad(\mathcal I\subseteq\mathcal L\text{ intersecting}).
                                                                    \tag{2}
$$
Denote the minimum by $\beta(\mathcal L)$. Equal weights $1/\binom{n-1}{k-1}$ on the $k$-sets work by Erdős–Ko–Rado. A rational minimum exists.

**Equivalence.** The following are equivalent.

1. There is a graph as in the price test satisfying (1).
2. $\beta(\mathcal L)<2+1/r$.
3. There is no rational solution to the displayed price inequalities, allowing positive rational point weights and nonnegative rational masses of intersecting families.

Indeed count vertex labels with multiplicity and divide by $a$ to get (2). Conversely clear denominators in (2) with multiplier $a$ and put an edge on every disjoint pair of copies. All point columns are independent sets of size $a$. Every independent set has size at most $a$, since its distinct labels are intersecting. The strict bound on the total gives (1).

For the remaining equivalence the finite linear programming dual maximizes
$$
       \sum_i v_i-\sum_{\mathcal I} y_{\mathcal I},\qquad
       v(A)-\sum_{\mathcal I\ni A} y_{\mathcal I}\le1
               \quad(A\in\mathcal L)
$$
with $v$ unrestricted and $y\ge0$. At value at least $2+1/r$ scale both vectors to make the objective $2r+1$. The upper bound on the right becomes at most $r$. Add equal masses to any point and its full star to make every point weight positive. Extend all the intersecting families to maximal ones on the Boolean lattice. The old low demands survive. On their complements the opposite inequalities follow by self-duality. In the other direction divide a rational solution by $r$ and restrict the names to low sets to get a dual point of value $2+1/r$.

Precisely one more test is needed on the rationally feasible side. In coordinates indexed by $\mathcal L$ followed by one last coordinate, put $M_i=([i\in A])_A$ and $f_{\mathcal I}=([A\in\mathcal I])_A$. The cut supports an actual saving at some fold if and only if
$$
 (r\mathbf1,2r+1)\ \in\
 \sum_i\mathbb Z(M_i,1)
 +\sum_{\mathcal I}\mathbb Z_{\ge0}(-f_{\mathcal I},-1)
 +\sum_{A\in\mathcal L}\mathbb Z_{\ge0}(e_A,0).                    \tag{3}
$$
Here $e_A$ is a unit vector. The last summand is the slack in the low demands. The point coefficients can be made positive by adding stars, and then completed to any sufficiently large uniform weight. Conversely a saving gives exactly this expression. Replacing the integers by rationals in (3) gives the preceding linear alternative. Simply clearing denominators also multiplies $r$ and the final coordinate, so does not settle (3).

The earlier [weighted cut certificate](Weighted-Cuts.md#the-linear-alternative) gives a point of (2) of mass $2+1/k$. Include the initial $k$-set distribution and for each kept edge $(B,A)$ put its weight at both $B$ and $A^c$. Divide by $k$. The point equations follow by testing stars. For every maximal family $f$, the difference on this edge is $1-f(B)-f(A^c)$, giving exactly the intersecting bound.

For $n=2k+2$, (2) has mass **at least** $2+1/k$. The low $(k+1)$-sets are intersecting and have total weight at most one. The point equations summed over $N$ give $2k+2=k\sum b_A+\sum_{|A|=k+1} b_A$. Equality is exactly the [shadow test](Weighted-Cuts.md#a-shadow-test-on-two-extra-points). Multiply by $k$ and move the middle weights to the complementary high sets. The largest collection of low middle sets that can accompany an intersecting family of sites consists of all complements of high sets outside its shadow. This gives the shadow inequalities in both directions. The strict threshold in (1) still permits a larger total.

## Removing all inessential edges

Delete edges while preserving $\alpha(G)$. Every point column remains maximum, also on each component separately. A resulting isolated vertex would contain every point. A component consisting of an edge would give complementary labels. Both are impossible.

Here is a useful strict form of Hall's inequality, valid even before deleting edges. For each nonempty independent set $T$ one has
$$
                              |N_G(T)|>|T|.                       \tag{4}
$$
Otherwise take a minimal counterexample $T$ and write $B=N_G(T)$. Every proper nonempty subset of $T$ expands strictly. For nonempty $Y\subseteq B$ let $J$ consist of its neighbors in $T$. If $J\ne T$, strict expansion on $T\setminus J$ gives
$|T|-|J|<|B|-|Y|$. If $J=T$ then $|J|\ge |Y|$ directly. Thus $B$ can be matched into $T$. If $|B|<|T|$ every nonempty $Y$ has $|J|>|Y|$. Any maximum independent set meeting $B$ could replace its part in $B$ by all its missed vertices of $T$ and gain. Hence every maximum set contains $T$, contradicting the proper labels. If $|B|=|T|$, the same replacement forces every maximum set to take $|T|$ vertices of $T\cup B$. On each edge of a perfect matching it takes exactly one endpoint, again giving complementary labels.

Apply (4) to a maximum independent set in each component. Each component has positive defect, so at least one component still satisfies (1) by addition. We can therefore restrict the search to **connected $\alpha$-critical graphs**, in which deleting any edge increases the independence number. In particular $\beta(\mathcal L)>2$ by rational attainment and (4).

At each fixed defect $d\ge1$, Lovász's finite basis theorem gives a finite list of underlying graphs generating the connected $\alpha$-critical graphs of that defect by odd subdivisions. At defect two Andrásfai's theorem gives just $K_4$. See [Doignon, Fiorini and Joret, §6](https://samuel.fiorini.web.ulb.be/papers/fences.pdf#page=12) for these statements and the original references. The next calculation shows exactly what an odd subdivision asks of the cut.

## Independent exchanges after one joint choice

Choose a finite simple underlying graph $H$ with independence number $a_0$ and defect $d$. At each vertex $v$ choose a low branch set $A_v$. For every point $i$ define $J_i=\{v:i\in A_v\}$. Require
$$
                       |J_i|-|E(H[J_i])|=a_0                     \tag{5}
$$
for all points. Each $H[J_i]$ is then a matching with isolated vertices. Indeed deleting one endpoint per edge leaves an independent set, and two incident edges would let us save a deletion.

For every edge $vw$ choose an alternating path from $A_v$ to $A_w^c$ of length $2s_{vw}+1$. In order its steps are insertions, deletions, insertions and so on, ending with an insertion. Each step moves a **nonempty group**. Every point in the symmetric difference moves exactly once and all others stay fixed. Require low, high, low, high and so on throughout, with all visits in the band. This condition is symmetric in $v,w$ by reversal and complementation. After (5), choices on different edges are independent.

**Subdivision theorem.** These data are equivalent to a labeling of the graph replacing $vw$ by a path of length $2s_{vw}+1$, with the indicated branch labels, disjoint labels on edges and every point column maximum. The price test becomes
$$
                            a_0+\sum_{vw}s_{vw}>rd.               \tag{6}
$$
In particular for each pair of low sets use the largest feasible $s$ independently, rejecting the branch assignment if any required pair has no path.

**Proof.** Fix the selection $J$ of branch vertices in an independent set. A subdivided edge contributes at most $s$ internal vertices, or $s-1$ when both ends are selected. In the latter case $s=0$ forbids the selection. These individual bounds are attained whenever allowed. The overall upper bound is $\sum s+|J|-|E(H[J])|\le\sum s+a_0$, attained from a maximum independent set of $H$. Subdivision preserves the defect. Equality for a point forces (5) and equality on every individual path.

Read an independent column on one such path as a binary word. Distinct endpoints give perfect alternation. Equal endpoints give exactly one consecutive pair of zeros and otherwise alternation. This follows by counting the ones, since no two are adjacent. Complement the odd positions, numbering from zero. The column now changes exactly once for equal original endpoints and stays constant otherwise. In a step all changes are insertions at an even start and deletions at an odd start, by disjointness. None is empty since complementary low sets are forbidden. This gives the asserted exchange path. Conversely complementing odd positions on such a path gives disjoint adjacent labels and exactly the extremal internal counts for every column. This proves both directions.

## Defect one is a circular partition

At defect one the graph after edge deletion is an odd cycle. Here is a direct proof. Let $I$ be a maximum independent set of size $a$ and $B$ its complement of size $a+1$. There is an edge $xy$ in $B$. By (4) match $I$ onto $B-x$ and separately onto $B-y$. In the symmetric difference of the matchings there is an even path between $x$ and $y$. Close it by $xy$. The remaining vertices have a perfect matching from either of the two matchings. Any maximum independent set saturates the odd cycle bound and takes exactly one vertex of every remaining matched pair. Such a pair would have complementary labels. Thus the cycle spans and suffices by itself.

On a cycle of length $2a+1$ each point column omits both ends of exactly one edge and alternates everywhere else. Group the points according to this edge. Every group is nonempty, and each row is a union of $a$ consecutive groups when the edges are read in strides of two. Conversely such a circular partition with all $a$-windows low gives the cycle by reading window starts in strides of $a$. Disjoint windows at that stride use all but one block. Each point occurs $a$ times.

Thus **a defect-one obstruction to a saving is exactly a partition of $N$ into $2a+1$ nonempty circular blocks with all unions of $a$ consecutive blocks low, for some $a>r$**. Equivalently complement alternate rows along the cycle to get the alternating path with group moves from a low set to its complement. At $a=k$ it has single-point deletions precisely when one can start at a row of size $k$. This recovers the [directed path](Cut-Paths.md#a-question-on-the-boolean-lattice) since any consecutive insertions there can be grouped. At $n=2k+2$, $r=k-1$, only $a=k$ is possible, the sole double block leaves a window of size $k$, and the question is exactly the antipodal one-change problem.

## What is left

For the full marked theorem one can try to prove $\beta(\mathcal L)<2+1/(k-1)$ for every cut. This is necessary and sufficient for the rational relaxation just specified. If that stronger claim fails, the obstruction to the original problem is exactly (3) on the surviving cuts. The finite basis theorem has no uniform bound on the defect needed in (6). The value of (5) is that it keeps all endpoint choices together while isolating the exchanges that really can be made separately.
