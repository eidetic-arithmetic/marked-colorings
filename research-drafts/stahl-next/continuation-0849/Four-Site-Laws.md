# Pair kernels and the first failure of common four-site laws

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Sol developed the explicit kernel, the incidence certificate and the two rigidity proofs.

[The quantitative gap](Four-Site-Gap.md#a-gap-independent-of-the-number-of-layers) removes the exact overlap assumption. The contrast below isolates the marginal consistency needed by that proof.

## The relaxation

Use $k\ge2$. The two-point test requires a probability vector on target overlap for each source overlap, the diagonal and disjointness conditions, the parity support bounds below, and preservation of every positive semidefinite target kernel depending just on overlap under this averaging.

Let $n=2k+h$, let $q=h+1$, and equalize all marks to a nonnegative integer $s$. A saving would give a homomorphism from $KG(n,k)$ to $KG(N,b)$, where $N=ns+q$ and $b=ks+1$. The two-point positive-semidefinite relaxation, with even and odd graph-distance support conditions, is feasible exactly when $q\ge n/k$ for $h\ge1$. In particular it is feasible at every $h\ge2$, $k\ge3$ and every $s\ge0$.

## The exact pair kernel

Write $p_i=i/k$. The conditional target overlap at source overlap $i$ has distribution
$$
 T_{i,si}=1-p_i,\qquad T_{i,si+1}=p_i,
$$
with all other entries zero. This includes $T_{0,0}=1$ and $T_{k,b}=1$. For every source site $S$ and extra label $a\in[q]$, put
$$
 L(S,a)=([s]\times S)\sqcup\{a\},
$$
using the same copy of $[q]$ for all sites and disjoint from the point-star copies. These are actual $b$-sets on the $N$-point target ground. For $|S\cap T|=i$, define a pseudojoint matrix on pairs of labeled sites by
$$
 J_{(S,a),(T,c)}=\begin{cases}
 p_i/q,&a=c,\\
 (1-p_i)/(q(q-1)),&a\ne c.
 \end{cases}
$$
Each pseudojoint block is nonnegative, sums to one and has both marginals uniform. The block-constant-in-label sector of $J$ is the constant kernel $1/q$ on sites. The label-orthogonal sector is proportional to $p_i-1/q$. This latter kernel is positive semidefinite when $k/n\ge1/q$, because
$$
 p_{|S\cap T|}-k/n=\frac1k\sum_{x\in[n]}(1_{x\in S}-k/n)(1_{x\in T}-k/n).
$$
Thus $J$ itself is positive semidefinite.

Given any positive semidefinite matrix $K$ on target vertices, pull it back along $(S,a)\mapsto L(S,a)$, take its entrywise product with $J$, and compress by summing over labels at both ends. These three operations preserve positive semidefiniteness. If $K(S',T')$ is radial in the target overlap, its compressed value at source overlap $i$ is exactly $\sum_jT_{i,j}K(j)$, by the two possible overlaps of the displayed lists. In particular this simultaneously gives every target zonal positive-semidefinite test, including nonnegative coefficients on all source levels.

The converse comes from the degree-one target zonal kernel $Z(j)=(Nj-b^2)/(b(N-b))$. Its source pullback, if positive semidefinite, has diagonal one and edge value $-b/(N-b)$. Let $A$ be the source Kneser adjacency. Its top eigenvalue is $\lambda_{\max}=\binom{n-k}k$ and its least eigenvalue is $-\binom{n-k-1}{k-1}=-\lambda_{\max}k/(n-k)$. Pairing $A-\lambda_{\min}I$ with the positive semidefinite source matrix gives $-b/(N-b)\ge-k/(n-k)$, hence $nb\le kN$, or $q\ge n/k$. Thus the relaxation in this family has exactly the fractional chromatic obstruction and no more.

## Graph-distance support, separately in the two parities

A source two-step walk can exchange at most $h$ ground points. Conversely any exchange of at most $h$ points can be made in two steps by choosing a common disjoint neighbor. For source overlap $i$, the least even walk length is therefore $2\lceil(k-i)/h\rceil$. The least odd walk length is $2\lceil i/h\rceil+1$: the final disjoint neighbor can have source intersection with the starting site as large as $k-i$, and no larger. For target slack $H=N-2b=sh+h-1$, admissibility of a target overlap $j$ thus requires
$$
 b-j\le H\lceil(k-i)/h\rceil,\qquad j\le H\lceil i/h\rceil.
$$
For the displayed kernel, whenever $i<k$ its first left side is at most $s(k-i)+1\le H\lceil(k-i)/h\rceil$ as $h\ge2$ and the ceiling is at least one. At $i=k$ the first left side vanishes. Whenever $i>0$, the second left side is at most $si+1\le H\lceil i/h\rceil$. At $i=0$ it vanishes. Backtracking realizes all longer allowed lengths of the same parity, so these inequalities enforce every single-pair path-length restriction.

## Exact-mean rigidity under coherent four-site laws

Let $k\ge2$, $h\ge1$ and suppose all target lists have integer size $b$. Assume actual joint list laws on all collections of at most four source sites, coherent on overlapping subcollections. Suppose disjoint source sites have disjoint lists and
$$
 \mathbb E|P_S\cap P_T|=(b/k)|S\cap T|.
$$
Then $k\mid b$. This needs no symmetry, no other restrictions on the pair distributions, and no PSD assumption. Conversely, if $k\mid b$ and the target palette has at least $bn/k$ names, use $b/k$ copies of the star at every point. This realizes a deterministic global law.

Choose a source $k$-set $U$, a disjoint ordered core $K_0$ of size $k-1$, and two distinct additional points $w,z$. The two points exist even at $h=1$, because $n-(2k-1)=h+1$. For each nonempty $I\subseteq U$, let $S_I$ consist of $I$ and the first $k-|I|$ core points. Write $Z_I=P_U\cap P_{S_I}$, so $Z_U=P_U$. For nested $I\subseteq J$, the site $S_J$ is on a Hamming geodesic between $U$ and $S_I$. The exact mean makes the expected target triangle excess zero. Its pointwise nonnegativity shows it vanishes almost surely, giving $Z_I\subseteq Z_J$.

Use $E=K_0+w$ and $D_i=(U\setminus\{i\})+z$ for each $i\in U$. For nonempty $J\subseteq U\setminus\{i\}$, put $C=S_J$. The site $E$ is disjoint from $D_i,U$. The overlap of $C$ with $E$ is $k-|J|$, and its overlaps with $D_i,U$ are both $|J|$. In the quadruple $(C,E,D_i,U)$, counting inside $P_C$ gives
$$
 |P_C\cap P_{D_i}\cap P_U|\ge |P_C\cap P_E|+|P_C\cap P_{D_i}|+|P_C\cap P_U|-b.
$$
The right side has mean $b|J|/k$, equal to the mean of the upper bound $|P_C\cap P_U|$. Thus $Z_J\subseteq P_{D_i}$ almost surely in the shared triple. The quadruple $(C,D_i,U,S_{\{i\}})$ has $D_i$ disjoint from $S_{\{i\}}$, so it gives $Z_J\cap Z_{\{i\}}=\varnothing$. Consequently $(U,S_J,S_{\{i\}},S_{J\cup\{i\}})$ gives
$$
 Z_{J\cup\{i\}}=Z_J\sqcup Z_{\{i\}}\quad\text{almost surely},
$$
by nesting and equality of the expected sizes.

For distinct $i,j$, disjointness gives $Z_{\{i\}}\subseteq P_{S_{\{i\}}}\setminus P_{S_{\{j\}}}$ in their joint with $U$. Both sizes have mean $b/k$, so they are equal almost surely, and likewise for $j$. Since the two site lists have equal sizes, $|Z_{\{i\}}|=|Z_{\{j\}}|$ almost surely. Enumerate $U=\{1,\ldots,k\}$ and $J_t=\{1,\ldots,t\}$. Starting from $|Z_{J_1}|=|Z_{\{1\}}|$, transfer an equality $|Z_{J_t}|=t|Z_{\{1\}}|$ to reference singleton $t+1$ using $(U,S_{J_t},S_{\{1\}},S_{\{t+1\}})$. The additivity quadruple gives $|Z_{J_{t+1}}|=(t+1)|Z_{\{t+1\}}|$, and the corresponding quadruple with $S_{\{1\}}$ transfers back to reference singleton 1. At $t=k$ this gives $b=k|Z_{\{1\}}|$ almost surely.

### Three-site laws with conditioned positive semidefiniteness

Coherent three-site laws also suffice if the singleton-moment matrix, including the constant random variable, is positive semidefinite after conditioning on each possible actual list at one fixed anchor site $U$. Its entries involve at most three source sites. Ordinary unconditioned singleton-moment PSD does not suffice, as the extra-label construction in this paper gives that PSD along with coherent three-site laws.

Condition on $P_U=p_0$, with positive probability. Use a Gram vector $v_{S,c}$ for each color-presence bit and a unit vector $1$ for the constant. Every linear relation among the source incidence vectors has zero aggregate unconditional second moment by the exact overlap mean. That second moment is a weighted sum of nonnegative conditional squared norms, summed over labels. The same relation therefore vanishes separately for each label in each condition. The source incidence vectors span the ground-point vector space, so write $v_{S,c}=\sum_{i\in S}w_{i,c}$.

For disjoint $S,T$, $\langle v_{S,c},v_{T,c}\rangle=0$. For fixed $T$, varying $S$ over all $k$-sets of its complement shows that the numbers $\sum_{j\in T}\langle w_{i,c},w_{j,c}\rangle$, $i\notin T$, are equal and have zero sum on any $k$-set, so all are zero. Here $n-k\ge k+1$. For fixed $i$, vary $T$ over all $k$-sets avoiding $i$, similarly forcing every off-diagonal entry $\langle w_{i,c},w_{j,c}\rangle$ to be zero. If $c\notin p_0$, then $v_{U,c}=0$, so its orthogonal weights on $U$ vanish. If $c\in p_0$, every site in the complement of $U$ has conditional $v_{S,c}=0$, and the weights outside $U$ vanish.

Actual list sizes give the vector identity $\sum_c v_{S,c}=b1$; this follows by zero squared norm of the difference, using the same-site conditional moments. Varying the site then yields $\sum_c w_{i,c}=(b/k)1$ at every point. Take $S$ meeting $U$ exactly at $i$. The preceding weight restrictions show $\sum_{c\in p_0}v_{S,c}=(b/k)1$. In the actual conditional law this states that the integer overlap $|P_S\cap p_0|$ has variance zero and equals $b/k$. Thus $k\mid b$.

## Small shared-four obstructions

For $k=4$, take five disjoint two-point blocks $P,Q_0,Q_1,Q_2,Q_3$ and source sites $A=P+Q_1,B=P+Q_2,C=P+Q_3,U=Q_3+Q_0,V=Q_2+Q_3$. The lists in the next sentences denote their images. For $b=4s+1$, in quadruple $(U,A,B,C)$ the list $U$ is disjoint from $A,B$, and $U,A,B$ each have expected overlap $2s+1/2$ with $C$. Inclusion-exclusion forces $\tau=|A\cap B\cap C|$ to have mean at least $2s+1/2$, so it equals the size of every pair intersection among $A,B,C$ almost surely. In quadruple $(V,A,B,C)$, $V$ is disjoint from $A$. Each of $B,C$ is covered by its disjoint intersections with $A,V$, since each pair of means sums to $b$. The intersections $V\cap B$ and $V\cap C$ are disjoint since $B\cap C\subseteq A$. Each has size $b-\tau$, so $\tau\ge2s+1$ by integrality, contradicting the mean $2s+1/2$.

For $k=3$, on eight points use $A=xya,B=xyb,C=xyc,U=abc,D=cuv,E=xyw$. Let $b=3s+1$. In quadruple $(D,A,B,C)$, inclusion-exclusion forces the pair intersections among $A,B,C$ to equal their common intersection, of size $\tau$ with mean $2s+2/3$. In $(E,D,U,C)$, the list $E$ is disjoint from $D,U$, and the expectations of its intersection and those of $D,U$ with $C$ are $2s+2/3,s+1/3,s+1/3$. The same bound forces $U\cap C\subseteq D$. Therefore $(A,D,U,C)$ gives $U\cap A\cap C=\varnothing$, using disjointness of $A,D$. Finally in $(U,A,B,C)$ the common intersection of $A,B,C$ misses $U$, so the three intersections of $U$ with these lists are pairwise disjoint. Their expected total is $3s+1=b$, so they partition $U$ almost surely. When $\tau\ge2s+1$, each part has size at most $s$, an impossibility. Thus $\tau\le2s$ almost surely, contrary to its mean.

## Actual distributions for three and four sites

For three sites, write $p_{ab}=|S_a\cap S_b|/k$. An equality pattern on labels is a partition of their indices. Put $u=\max\{0,(p_{12}+p_{13}+p_{23}-1)/2\}$, choose the all-equal partition with probability $u$, each pair-only pattern with probability $p_{ab}-u$, and the all-distinct pattern with probability $1-\sum p_{ab}+2u$. These are nonnegative because $p_{ab}+p_{ac}-p_{bc}\le1$, an immediate inclusion-exclusion bound within $S_a$. Injectively label the partition blocks by uniformly chosen distinct labels in $[q]$, which is possible for $q\ge3$. Copy the ordinary star part as above. This gives the stated pair kernel as the actual pair marginals of the triple.

For four sites and $q\ge4$, the overlap correlations also admit an actual four-way joint for each individual quadruple. Here is a small exact certificate. For a nonempty membership mask $A\subseteq[4]$, let $w_A$ be the number of points with that membership mask divided by $k$. Then $w_A\ge0$, $\sum_{A\ni i}w_A=1$, and $p_{ij}=\sum_{A\supseteq\{i,j\}}w_A$. Any extreme point of this fractional cover polytope has at most four linearly independent supported masks: otherwise a kernel vector on the support permits perturbation both ways. Up to permuting the four coordinates there are the ten cases in the table. They can be checked by taking each support of at most four masks, solving its four linear equalities, and rejecting a dependent support or any nonpositive coordinate. The listed convex decompositions verify each case directly. Masks are in binary with index 1 at the least significant bit. The four digits in a partition word identify its blocks.

| Positive masks and weights | Distribution on partition words |
|---|---|
| $1,2,4,8$ each 1 | `0123` with weight 1 |
| $1,2,12$ each 1 | `0122` with weight 1 |
| $1,14$ each 1 | `0111` with weight 1 |
| $3,12$ each 1 | `0011` with weight 1 |
| $15$ with weight 1 | `0000` with weight 1 |
| $1,6,10,13$ each 1/2 | `0100`, `0101`, `0110`, `0111` each 1/4 |
| $1$ with weight 1 and $6,10,12$ each 1/2 | `0111`, `0112`, `0121`, `0122` each 1/4 |
| $3,13,14$ each 1/2 | `0000`, `0122` each 1/2 |
| $3,5,9$ each 1/3 and $14$ with weight 2/3 | `0001`, `0010`, `0100` each 1/6 and `0111` with weight 1/2 |
| $7,11,13,14$ each 1/3 | `0000` with weight 1/3 and `0001`, `0010`, `0100`, `0111` each 1/6 |

For three labels, any such law can be converted to use at most three blocks as long as $S=\sum_{i<j}p_{ij}\ge1$. If $z$ is its all-distinct mass and a nontrivial partition $\pi$ has $r$ coincident pairs, replace mass $\epsilon$ of $\pi$ and mass $(r-1)\epsilon$ of the all-distinct partition by mass $\epsilon$ of each corresponding pair-only partition. Every pair probability stays unchanged. The total capacity $\sum_{\pi\ne\mathrm{distinct}}(r(\pi)-1)w_\pi=S-(1-z)$ is at least $z$, so eliminate all of it. The source gives $S\ge(4k-n)/k$, hence the condition holds when $n\le3k$, in particular width two and $k\ge2$.

The rows can be mixed according to any convex decomposition of the actual incidence weights into extreme points. As for triples, a uniform injective assignment of extra labels to blocks and the honest point-star copies then give the required actual target lists. This is pointwise four-way consistency of the pair kernel. It does not prescribe one shared triple joint across all quadruples. The earlier minimum formula for $u$ need not extend: take sets $D=xyz$, $A=xya$, $B=xzb$, $C=ycd$ on seven distinct points, with enough unused points to reach the correct order. Then the three minimum triple probabilities for the triples containing $D$ sum to $1/2$, and the minimum all-equal probability on $ABC$ is zero. Any four-way joint would require the former sum minus the latter to be at least $p_{DA}+p_{DB}+p_{DC}-1=2/3$. Indeed at each realized partition, the number of equal triples containing $D$, minus the indicator that $ABC$ are all equal, is at least the size of the block of $D$ minus two. This gives the claimed incompatibility of that particular triple choice.

The exact mask enumeration and rational partition mixtures are replayed by [four_incidence_vertices.py](four_incidence_vertices.py).

## Five sites can already fail pointwise

For $k=3$ place disjoint private point blocks of successive sizes $2,1,2,1,1$ on the five edges of a pentagon. Take the site at each vertex to consist of its two incident edge blocks and, where needed, a private point to reach size three. There are eight ground points used, so it fits every requested width $h\ge2$ by adding unused points. Its nonneighbor overlaps are zero and the sum of neighbor probabilities $i/k$ equals $7/3$. In any equality partition with those pair marginals, each block has size at most two and a paired block must be a pentagon edge, since nonneighbors have probability zero of equality. Such a partition has at most two paired edges. This contradicts sum $7/3$ and uses no restriction on the number of extra labels. The same obstruction already exists for $k=2$ by putting one point on each edge.

For the displayed copied-star construction this already excludes five-site star-copy partitions at $k=3$. For arbitrary target lists and every $s$, take $k=4$ and five two-point cyclic edge blocks instead. Then every source site takes two incident blocks, with no private point. Write each target edge overlap as $2s+\epsilon_e$ with $\epsilon_e\in\{0,1\}$. At each target site its two neighboring intersections are disjoint, as the two neighbors are nonadjacent in the pentagon and have disjoint lists. Hence consecutive $\epsilon_e$ sum to at most one. They form a matching of at most two edges, contrary to expected total $5/2$. This is an obstruction on a single five-site type, in addition to the shared-four obstructions.
