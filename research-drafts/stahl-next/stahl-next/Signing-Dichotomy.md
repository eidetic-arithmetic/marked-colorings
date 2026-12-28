# Sparse cuts inside the two colors

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Signing cost](Signing-Costs.md#three-is-the-strict-threshold) · [Uniform edge weights](Low-Signing-Costs.md)

On the $m$-subsets of $n=2m$ points sample a uniformly directed Johnson edge $X,Y$. Use $\delta_f=[f(X)\ne f(Y)]$ and $I(f)=m\mathbb E\delta_f$. The bits of any point function are denoted by $\chi_i$. Put
$$
    s_{ij}=\Pr(h(X)=h(Y)\mid X\triangle Y=\{i,j\}),\qquad
    d_i=\sum_{j\ne i}s_{ij}.
$$

## Two alternatives above the price threshold

Fix $1<\beta<2$. There are constants $C,\eta,\delta_0>0$ depending only on $\beta$ such that the following holds for large $m$ and all $0<\delta\le\delta_0$.

Let $h$ be antipodal with $\tau(h)\ge3$ and put $I=I(h)$. Then at least one of the following exists.

1. A complement-invariant set $A$ of density $\alpha\in[\delta,2\delta]$ whose indicator $q$ satisfies
   $$
       I(q)\le C\alpha I,\qquad
       m\Pr(\delta_q=1,\ \delta_h=0)\le C\alpha.
   $$
2. An antipodal signing $f$ differing from every point function and its opposite on at least a fraction $\delta$ of the layer, satisfying
   $$
       I(f)\le (1+C\delta)I/\beta,\qquad
       m\Pr(\delta_f=1,\ \delta_h=0)\le C .
   $$

**One may fix any $1<\beta<3$** if the number of points with $d_i<\eta(n-1)$ is different from one. The constants may again depend on $\beta$. The condition isolates a point whose exchange almost always changes the signing, allowing any number of such points greater than one.

For example if $I$ grows, the second alternative has smaller total variation by a fixed factor at sufficiently small fixed $\delta$. Its changes on agreements of $h$ have bounded total variation. The first alternative instead gives a cut inside the two colors with outgoing measure of order at most $\alpha/m$.

### A fractional degree calculation

Let $R$ be a subset of the points and $s'_{ij}$ be the fraction of *all* exchanges of $i,j$ which are retained and have equal target color. Retain only exchanges between vertices in a set $G$ of density at least $1-\delta$. In particular $s_{ij}-4\delta\le s'_{ij}\le s_{ij}$. Each endpoint conditional on the exchanged pair is uniform on sets splitting that pair, of density $m/(2m-1)>1/2$.

For any $A$ of $a$ points, writing both matrices with zero diagonal, we have
$$
         \sum_{i,j\in A}s_{ij}\ge a^2/2-2a.                         \tag{1}
$$
Indeed take a uniform $(m-1)$-set $K$. Among the indices $i\in A\setminus K$ count ordered pairs of equal colors of $K+i$, including the diagonal. This is at least $|A\setminus K|^2/2$. Take expectations, use Jensen, and divide by $\Pr(i,j\notin K)$ for distinct $i,j$. The diagonal costs at most two per point, and $\Pr(i\notin K)^2\ge\Pr(i,j\notin K)$. Thus $\sum_{i,j\in A}s'_{ij}\ge a^2/8$ for $a\ge8$ and $\delta\le1/32$.

Suppose $\sum_{j\in R\setminus i}s'_{ij}\ge\eta(n-1)/2$ on $R$, and the demands $b_i$ lie in $[2\kappa(n-1),n-1]$ with $0<\kappa<1/4$. For large $n$ there are symmetric $0\le y_{ij}\le L=16/(\kappa\eta)$ such that
$$
                  \sum_{j\in R\setminus i}s'_{ij} y_{ij}=b_i .   \tag{2}
$$
By separation from the linear image of a box, it suffices that
$$
        \sum b_i x_i\le L\sum_{i<j\in R}s'_{ij}[x_i+x_j]_+
$$
for every real $x$. It suffices to check $x_i\in\{-1,0,1\}$ by integrating over positive thresholds of $|x_i|$ with signs retained. Positive parts of pair sums integrate correctly, including when the signs differ.

Let $A,D$ be the positive and negative sets, of sizes $a,d$. If $d\ge a/(2\kappa)$ the left side is nonpositive. Otherwise the sum on the right before multiplying by $L$ includes each row total of $A$ less its entries to $D$. For $a\le\kappa\eta(n-1)/2$ it is at least $a\eta(n-1)/4$. For larger $a$, it is at least $a^2/8$ by (1), hence at least $a\kappa\eta(n-1)/16$. This proves (2).

### Equal point prices on a dense remaining set

The uniform weights have point minimum $1/m$, by the odd Johnson spectral gap. Hence $I\ge\tau(h)\ge3$. Take
$$
        t=\beta/I,\qquad \kappa=(1-\beta/3)/4,\qquad
        w_0=t+\kappa[\delta_h=0].
$$
We prove that on the graph induced by **any** complement-invariant $G$ of density at least $1-\delta$, one can increase the retained weights $w_0$ to symmetric weights $w$ satisfying
$$
 \mathbb E w\delta_i=1/m\ (\text{all }i),\qquad
 m\mathbb E w\delta_h<3,\qquad
 m\mathbb E[w\delta_i\mid X]\le B\ (\text{every }X,i) .              \tag{3}
$$
Here $B$ depends only on $\beta$. Removed edges have weight zero. This assertion concerns the point equations and target cost. Whether some other signing pays less will produce the alternatives.

Choose $\eta>0$ sufficiently small in terms of $\beta$, then $\delta_0$ sufficiently small in terms of $\eta,\beta$. For example one may use
$$
   \eta=\min(10^{-3},(3-\beta)/100),\qquad
   \delta_0=\kappa\eta/100 .
$$
Peel points one at a time as long as a remaining point has $s$-row sum less than $\eta(n-1)$ on the remaining points. Write $P$ for the peeled set of size $p$ and $R$ for the rest. It follows from (1) that $p\le4\eta(n-1)+4$, since the internal ordered sum on $P$ is at most $2p\eta(n-1)$. Thus every peeled point has original row sum at most $6\eta(n-1)$ for large $n$.

For distinct $i,j\in P$ we have $s_{ij}\ge1-30\eta$. Indeed for each $l$ different from them, on a uniform $(m-1)$-set $K$ off $i,j,l$, disagreement of $K+i,K+j$ requires one to agree with $K+l$. The probability of disagreement of $K+i,K+j$ under this restriction need not equal $1-s_{ij}$. Average it over uniform $l\ne i,j$. The resulting $K$ is uniform off $i,j$, since each such $K$ leaves equally many choices of $l$. The two agreement probabilities are at most $2s_{il}$ and $2s_{jl}$ by conditioning. Thus $1-s_{ij}\le2(d_i+d_j)/(n-2)\le30\eta$. In particular $s'_{ij}\ge1/2$ within $P$.

Let $r_{ij}$ be the fraction retained of all exchanges of $i,j$. Each pair is exchanged with probability $1/[m(n-1)]$. Thus the residual demands in units of conditional mean weights are
$$
          b_i=(n-1)-\sum_{j\ne i}(t r_{ij}+\kappa s'_{ij}).
$$
They are between $3\kappa(n-1)$ and $n-1$. On $P$ they are between $(1-t-6\kappa\eta)(n-1)$ and $(1-t+4\delta)(n-1)$, so the ratio of largest to smallest there is below $1.1$.

If $p\ge3$, assign conditional mean addition
$$
       z_{ij}=\frac{b_i+b_j-(\sum_{l\in P}b_l)/(p-1)}{p-2}
$$
within $P$. The additions are nonnegative by the ratio bound and have the required row sums. Realize them by adding $z_{ij}/s'_{ij}$ on the retained equal-color exchanges of $i,j$. For $p=2$, use this same realization with $z_{ij}=\min(b_i,b_j)$. For $p=1$ no internal edge is used.

If one peeled point still needs a positive amount $b$, split that amount uniformly over all pairs joining it to $R$. On each such pair add $b/(|R|r_{ij})$ to every retained edge, of either color. This costs at most $b/(n-1)\le1$ in the normalized target price $m\mathbb E w\delta_h$. At $p=2$ we even have $b/(n-1)\le6\kappa\eta+4\delta<3-\beta$. If $p=1$, exactly one point had $d_i<\eta(n-1)$ initially, so this possibility occurs only under $\beta<2$. The target cost after these corrections is strictly below three since the initial cost is at most $tI=\beta$.

The remaining demands on $R$ are still at least $2\kappa(n-1)$, since the possible subtraction at one point there is at most $(n-1)/|R|$. Its retained equal-color row sums inside $R$ are at least $\eta(n-1)/2$ by the peeling rule. Apply (2), adding $y_{ij}$ only on the retained equal-color exchanges. This completes the point equations without further target cost.

For the local bound in (3), at any fixed vertex an exchange of $i$ with a given $j$ has probability at most $1/m^2$. For each row the sum over $j$ of maximal weights is at most $(1+L)n$ for the starting weights and the additions internal to $R$ together, plus $2n$ for each of the other two kinds of addition by the row sums and $s'_{ij},r_{ij}\ge1/2$ where used. Thus $B=16+4L$ suffices.

### Deletion and the two outcomes

Put $K=3B$. Starting with the whole graph, delete any nonempty complement-invariant $A$ of density at most $\delta$ from the remaining set $G$ if
$$
       m\mathbb E w_0(X,Y)\mathbf1_A(X)\mathbf1_{G\setminus A}(Y)
                       \le K\Pr(A).
$$
All densities and expectations use the entire original layer. The union $U$ of the deleted sets has outgoing $w_0$-boundary at most $K\Pr(U)/m$ by addition. If it reaches density $\delta$, stop. Its density is at most $2\delta$, so its indicator gives alternative 1 by using each summand of $w_0$ separately.

Otherwise continue until no deletion is possible. Use (3) on the remaining set. Since $\tau(h)\ge3$, some antipodal signing $f$ pays less than $1/m$ on these weights. It cannot differ from a point or its reversal on a set $A\subseteq G$ of positive density at most $\delta$. Indeed its cost reduction would require the outgoing $w$-boundary to $G\setminus A$ to be less than twice the part on exchanges involving the point. By (3) the latter part is at most $B\Pr(A)/m$. This contradicts the stopping rule, as $w\ge w_0$ on $G$. Agreement everywhere on $G$ is also impossible.

On $U$ extend $f$ by a fixed point function. Its $w_0$-payment within $G$ is less than $1/m$, within $U$ at most $\delta/m$, and across the two sides at most $2K\delta/m$. Using the two summands of $w_0$ separately now proves alternative 2, with an absolute choice of $C$ for each fixed $\beta$.
