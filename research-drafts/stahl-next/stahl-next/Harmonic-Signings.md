# Common minimum costs from high Johnson levels

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[The signing test](Signing-Costs.md#three-is-the-strict-threshold) · [Comparisons](Signing-Costs.md#comparisons-can-be-made-on-any-pairs)

Let $P$ be normalized Johnson adjacency on the $m$-sets of $2m$ points, with the uniform inner product. Write $V_{\le j}$ for the span of monomials in point indicators of degree at most $j$, $V_j=V_{\le j}\ominus V_{\le j-1}$, and $\Pi_j$ for the orthogonal projection. On $V_j$ the complement operator acts by $(-1)^j$ and $P$ acts by
$$
 p_j=1-\frac{j(2m+1-j)}{m^2}
     =-\frac1m+\frac{(m-j)(m-j+1)}{m^2}.
$$
For the complement rule, substitute $1-x_i$ in a monomial and look at its highest term. For the second rule, on a degree $j$ monomial $x_S$ we have
$$
 Px_S=p_j x_S+\frac{m-j+1}{m^2}\sum_{i\in S}x_{S-i}.
$$
Check separately when zero, one, or more than one member of $S$ is missing. Both operators are self-adjoint and preserve the degree filtration, proving the assertions.

Use signs $\pm1$, $\chi_i(X)=2[i\in X]-1$ and antipodal $h$. Let $H$ denote multiplication by $h$. First take $w(X,Y)=1+\rho h(X)h(Y)$ on the uniformly sampled directed edges, with $0\le\rho\le1$. For any signing $f$, its payment is
$$
  C_w(f)=\mathbb E_{X,Y} w(X,Y)[f(X)\ne f(Y)]
    =\tfrac12(1+\rho\langle h,Ph\rangle-\langle f,Bf\rangle),
   \qquad B=P+\rho HPH.
$$
The two directions and the complementary copies can be combined in the usual way. All comparisons below are symmetric under complement. A common positive minimum for the point assignments gives a certificate by dividing by that minimum.

## Reversed degree bounds

Suppose $h$ has no components in degrees below $r$. Then
$$
 H(V_{\le j})\subseteq V_{\ge r-j},\qquad
 HPH\preceq\sum_{j=0}^m p_{\max(r-j,0)}\Pi_j.                     \tag{1}
$$
The first assertion follows by testing against degrees strictly below $r-j$ and moving the product next to $h$. For the second expand $P=p_m I+\sum_{i<m}(p_i-p_{i+1})\Pi_{\le i}$. Orthogonal conjugation by $H$ sends the indicated projections onto subspaces of $V_{\ge r-i}$. Replacing them by the larger projections gives (1).

### Exact top level

If each $(m-1)$-set has equally many extensions of both colors, **$\tau(h)=1$ with all edges positive**. Indeed the hypothesis means $h\in V_m$. Necessarily $m$ is odd. Take $\rho=m/(m+2)$. Inequality (1) gives
$$
 \lambda_{\max}(B|_{\rm odd})\le\max_{1\le j\le m}(p_j+\rho p_{m-j})
        =p_1+\rho p_{m-1}=p_m+\rho.
$$
The maximum is at an endpoint by convexity. Both $h$ and all the $\chi_i$ attain equality, since $H\chi_i$ lies in the even level $m-1$. Thus every point and $h$ have the same minimum cost. The weights are proportional to $m+1$ on agreements and $1$ on changes.

The same point minimization works for weights
$$
            1+\rho\sum_s g_s(X)g_s(Y),\qquad
   g_s\in V_m,\quad\sum_s g_s(X)^2\le1
$$
for odd $m$. On the even space $P-p_{m-1}I$ is positive semidefinite. Expand it there into its nonnegative sum of initial projections as in (1). Writing $G_s$ for multiplication by $g_s$, each summed conjugate $\sum_s G_s\Pi_{\le i}G_s$ on the odd space is supported on degrees at least $m-i$ and is bounded by $I$. This follows from the first part of (1) and $\sum G_s^2\le I$. Hence
$$
 P+\rho\sum_s G_s(P-p_{m-1}I)G_s
   \preceq \sum_{j\ {\rm odd}}(p_j+\rho(p_{m-j}-p_{m-1}))\Pi_j
   \preceq p_1 I.
$$
Every $\chi_i$ attains equality. Restoring the diagonal $\rho p_{m-1}\sum G_s^2$ adds the same quadratic form value on every sign function. Strictly positive edge weights ensure a positive minimum.

## An asymptotic theorem

Take any sequence with $m\longrightarrow\infty$ and antipodal signings supported in levels $r$ through $m$ with $r/m\to1$. Write
$$
        b(X)=h(X)Ph(X),\qquad \bar b=\mathbb E b(X).
$$
**If $\mathbb E |b-p_r|=o(1/m)$, then $\tau(h)\to1$.** In particular this holds in each of the following situations.

* All signings lie in a single odd level $r=m-o(m)$.
* All signings are supported in levels at least $m-o(\sqrt m)$, with no further test. Indeed $\|b-p_r\|_2=\|(P-p_r I)h\|_2\le p_r-p_m=(m-r)(m-r+1)/m^2=o(1/m)$.
* More generally support in the interval $[r,s]$ suffices when $p_r-p_s=o(1/m)$.

Fix $2<\gamma<3$ and set $\rho=1-\gamma/m$. On odd functions the upper bound in (1) gives the relevant coefficients
$$
       p_j+\rho p_{\max(r-j,0)} .
$$
For $3\le j\le m$ the maximum is at $3$ or $r$ by convexity up to $r$ and decrease afterward. Since $p_{r-a}=p_r+o(1/m)$ for bounded $a$, for all odd real $v$ we have
$$
 \langle v,Bv\rangle
  \le (1+\rho p_r)\|v\|_2^2-
    \frac{2-o(1)}m\|\Pi_1v\|_2^2-
    \frac{\gamma-o(1)}m\|v-\Pi_1v\|_2^2.                        \tag{2}
$$
Indeed $p_3=1-6/m+O(m^{-2})$, and $p_r+\rho=1+\rho p_r-\gamma(1-p_r)/m$ with $p_r=o(1)$.

On even functions $H$ takes values in the odd space. Thus the same proof of (1) uses $p_{\max(r-j,1)}$ in place of $p_{\max(r-j,0)}$. For $j\ge4$ the maximum of $p_j+\rho p_{\max(r-j,1)}$ is at $4$ or $r-1$. Hence for every even $v$
$$
  \langle v,Bv\rangle\le (1+\rho p_r+o(1/m))\|v\|_2^2
       -\frac{\gamma+2-o(1)}m\|v-\Pi_{\le2}v\|_2^2.               \tag{3}
$$
The constants here come from $p_4=1-8/m+O(m^{-2})$ and $p_{r-1}+\rho p_1=1+\rho p_r-(\gamma+2+o(1))/m$.

All point payments are $(1+o(1))/m$, uniformly. Multiplication by $\chi_i$ takes any level $j$ into $j\pm1$ by the degree rule, its adjoint and parity. On levels $j\ge r$ the commutator with $P$ therefore has operator norm at most $2\max_{j\ge r}|p_{j-1}-p_j|=o(1/m)$, separating the raising and lowering parts. It follows that $\langle H\chi_i,P H\chi_i\rangle=\bar b+o(1/m)$.

### Discarding small sets with too little boundary

For a complementary-invariant set $U$ write $\alpha=\Pr(U)$ and
$$
        c(U)=\mathbb E\, w(X,Y)\mathbf1_U(X)\mathbf1_{U^c}(Y).
$$
This counts in just one direction. It equals the quadratic form of $I+\rho\operatorname{diag}(b)-B$ on $v=\mathbf1_U$. For an absolute constant $C$ we have $\|\Pi_{\le2} v\|_2^2\le C\alpha^{3/2}$ by Hölder and the dimension-independent fourth moment bound proved below. Thus (3) gives
$$
     m c(U)\ge(\gamma+2-o(1))(\alpha-C\alpha^{3/2})-o(1).        \tag{4}
$$
Here the final additive error is bounded by $m\mathbb E|b-p_r|$ and is uniform over $U$.

Choose constants
$$
             4<\theta<\theta'<\gamma+2
$$
and then a fixed $\delta>0$ so small that (4) yields $m c(U)\ge\theta'\alpha-o(1)$ whenever $\alpha\le2\delta$.

Starting with the entire graph, discard any nonempty complementary-invariant subset $A$ of the remaining vertices with $\Pr(A)\le\delta$ and
$$
  m\mathbb E\, w(X,Y)\mathbf1_A(X)\mathbf1_{G\setminus A}(Y)
           \le\theta\Pr(A),
$$
where $G$ is the current remaining set. Continue until no such subset exists. All probabilities keep the original denominator. At each stage the union $U$ of all discarded sets satisfies $m c(U)\le\theta\Pr(U)$ by addition, since every edge counted in its boundary was counted at the deletion of its first endpoint. Whenever this union has measure at most $2\delta$, (4) forces its measure to be $o(1)$ uniformly. Each step adds at most $\delta$, so a first crossing of $\delta$ is impossible for large $m$. Thus the final discarded union has measure $o(1)$.

Keep only edges inside $G=U^c$. The removed contribution to each point payment is at most $4\Pr(U)/m=o(1/m)$ by symmetry, since $w\le2$ and at every vertex exactly a $1/m$ fraction of the neighbors exchange a prescribed point.

### Making point costs exactly equal

For $i\ne j$ let $s_{ij}$ be the fraction of all $i,j$-exchanges which are retained and on which $h$ agrees. Put $S=(s_{ij})$ with zero diagonal and $D$ the diagonal matrix of its row sums. We have
$$
       D_{ii}=(1+o(1))m,\qquad S\succeq-2I.
$$
The first assertion follows from the point payments on the remaining edges, since $1-\rho=o(1)$ and each pair is exchanged with probability $1/[m(2m-1)]$. For the second take a uniform $(m-1)$-set $K$. At index $i$ use the vector in $\mathbb R^2$ equal to zero if $i\in K$ or $K+i\notin G$, and to the unit vector of color $h(K+i)$ otherwise. Divide the expected Gram matrix by $\Pr(i,j\notin K)$ for distinct $i,j$. This gives $S$ off the diagonal, and at most $(2m-1)/m<2$ on the diagonal.

If $c_i$ is the current payment of $\chi_i$, solve
$$
          (D+S)a = \big(m(2m-1)(1/m-c_i)\big)_i.
$$
The right side is $o(m)$ in each entry and $D+S\succeq(m-o(m))I$, so $\|a\|_2=o(\sqrt m)$. In each row $|(Sa)_i|\le\sqrt{2m}\|a\|_2=o(m)$, giving $\max_i|a_i|=o(1)$.

Add $a_i+a_j$ to each retained $i,j$-exchange on which $h$ agrees. Thus every point has payment exactly $1/m$, the retained target payment is unchanged, and the new weights on the retained edges $w'$ satisfy
$$
              w'\ge(1-o(1))w,\qquad \max w'\le2+o(1).           \tag{5}
$$

### A lower payment would have to be near a point

If along some subsequence an antipodal $f$ pays less than $1/m$, extend $f$ from $G$ to $U$ using any point function. The old $w$-payment inside $G$ is at most $(1+o(1))/m$ by (5), its payment inside $U$ is at most $2\Pr(U)/m$, and the boundary costs at most $2c(U)$. Thus $C_w(f)\le(1+o(1))/m$ on the whole graph. The formula for $C_w$, the hypothesis on $\bar b$ and (2) force $\|f-\Pi_1 f\|_2=o(1)$. We record the elementary rigidity argument.

Write $L=\Pi_1 f=\sum c_i\chi_i$ with $\sum c_i=0$. Since $\mathbb E L^2=\frac{2m}{2m-1}\sum c_i^2$, we have $\sum c_i^2\to1$. The sixth moment is bounded. Generate a uniform middle set by a uniform matching and independent choices within its pairs. Given the matching, $L$ is an independent sign sum with squared coefficients summing to at most $2\sum c_i^2$. Expanding its sixth power gives the bound. Thus $L^2\to1$ in probability implies $\mathbb E L^4\to1$. On the other hand
$$
          \mathbb E L^4=3(\sum c_i^2)^2-2\sum c_i^4+o(1).
$$
Indeed products of two distinct point signs have mean $-1/(2m-1)$, and of four distinct signs $3/((2m-1)(2m-3))$, by multiplying $\sum\chi_i=0$ by one and three distinct signs respectively. The sums of coefficients for each repetition pattern in the fourth power are bounded, by inclusion-exclusion in terms of the power sums of the $c_i$ and $\sum c_i=0$. Hence $\sum c_i^4\to1$. Some $|c_i|\to1$, proving the assertion after global reversal of $f$ if necessary.

Write $A=\{X\in G:f(X)\ne\chi_i(X)\}$ after the choice of sign. Thus $A$ is complementary-invariant with measure $o(1)$ and nonempty since the payment is strictly lower. Switching $\chi_i$ on $A$ reduces the cost only when the $w'$-boundary to $G\setminus A$ is less than twice its share on edges exchanging $i$. The latter share, measured in the outgoing direction, is at most $(2+o(1))\Pr(A)/m$ by (5). But the boundary in this direction exceeds $(1-o(1))\theta\Pr(A)/m$ by the stopping rule and (5). This is impossible as $\theta>4$.

The point assignments therefore attain the minimum $1/m$. The target payment is at most
$$
   C_w(h)=\tfrac12(1-\rho)(1-\bar b)=(\gamma/2+o(1))/m .
$$
Dividing by $1/m$ and taking $\gamma\downarrow2$ proves the theorem.

### Fourth moments on the slice

For fixed $J$, the $L^4$ and $L^2$ norms of every member of $V_{\le J}$ are comparable with constants independent of $m$. We include a short proof. Use products $\chi_I=\prod_{i\in I}\chi_i$. In degree $j$ choose coefficients with
$$
      \sum_{i\notin K} c_{K+i}=0\qquad (|K|=j-1).
$$
Any polynomial can be reduced to this form one degree at a time. Decompose its coefficient vector into the kernel of the displayed map and the image of its transpose. Each transpose term is a multiple of $\chi_K\sum_{i\notin K}\chi_i$, of lower degree on the slice since $\sum_i\chi_i=0$.

For $F_j=\sum_{|I|=j}c_I\chi_I$ in this form, $\sum_{I\supset K} c_I=0$ whenever $|K|<j$, by iteration. Thus $F_j$ is orthogonal to all lower terms, grouping according to $I\cap K$ and using inclusion-exclusion. For a fixed $J'$ of size $j$, the same grouping gives
$$
 \sum_{I:\ I\cap J'=K}c_I=(-1)^{j-|K|}c_{J'},\qquad K\subseteq J'.
$$
Consequently
$$
  \mathbb E_{\rm slice} F_j^2
       =\sum_I c_I^2 \sum_{l=0}^j(-1)^l\binom jl
                      \mathbb E_{\rm slice}\chi_{[2l]}
       \ge\sum_I c_I^2 .
$$
Indeed the moments of odd products vanish and the moments of $2l$ distinct signs are
$$
      \frac{(-1)^l(2l-1)!!}{(2m-1)(2m-3)\cdots(2m-2l+1)},
$$
by multiplying $\sum_i\chi_i=0$ by a product of $2l-1$ distinct signs. Thus the reduced polynomial $F=\sum_{j\le J}F_j$ extended to independent signs has $\|F\|_{2,\rm cube}\le\|F\|_{2,\rm slice}$.

The same moments show that the slice density relative to independent signs, projected onto cube degrees at most $4J$, has bounded $L^2$ norm. Indeed each squared moment in degree $2l$ is $O_J(m^{-2l})$, and there are $O_J(m^{2l})$ terms. Apply Cauchy-Schwarz to this projection against $F^4$, and the independent-sign bound
$$
       \|F\|_{8,\rm cube}^2\le\sum_I7^{|I|}c_I^2.
$$
For the last bound write $F=A+\chi_i B$, average the eighth power in $\chi_i$ and use
$\tfrac12((A+B)^8+(A-B)^8)\le(A^2+7B^2)^4$
followed by the triangle inequality in $L^4$ and induction. This proves the required fourth moment estimate.

## A family of weights independent of the target signing

The preceding argument gives a vector-valued test with no sign condition on the vectors.

**Theorem.** For each $m$ take real vectors $u_X$ in the unit ball of any finite dimension. Assume that every coordinate function is supported in levels $r$ through $m$, where $r=m-o(\sqrt m)$. Fix $2<\gamma<3$, $\rho=1-\gamma/m$ and use ordinary weights
$$
                w(X,Y)=1+\rho\langle u_X,u_Y\rangle .
$$
There are weights for which every point has minimum cost exactly $1/m$ and which, before combining opposite copies, are bounded above edgewise by $(1+o(1))w$. In particular for any antipodal target signing $h$,
$$
           \tau(h)\le (1+o(1))m\mathbb E w(X,Y)[h(X)\ne h(Y)].
$$
The error is uniform over the dimension and the choice of the vectors with the stated support, for each fixed sequence of cutoffs and fixed $\gamma$.

When necessary replace $u_X$ by $(u_X,u_{\bar X})/\sqrt2$ and average opposite copies of the weights. This preserves support and does not change the cost of any antipodal signing. For the edgewise statement, after adjusting the averaged weights, return each opposite pair to its original proportions. Thus suppose the kernel is invariant under complementation. Let $G_s$ be multiplication by coordinate $s$, and put
$$
 Q=P-p_m I,\qquad B_*=P+\rho\sum_s G_s Q G_s,\qquad
 b_*(X)=\sum_s u_s(X)(Q u_s)(X).
$$
The Laplacian of the weights is $I+\rho\operatorname{diag}(b_*)-B_*$. Since $p_r-p_m=o(1/m)$, Cauchy-Schwarz gives $\mathbb E|b_*|=o(1/m)$, using $\sum_s\|Q u_s\|_2^2\le(p_r-p_m)^2$. The ordinary point costs are $1/m+o(1/m)$, since $G_s\chi_i$ is supported in degrees at least $r-1$ and $p_{r-1}-p_m=o(1/m)$.

The projection proof in (1) gives
$$
     B_*\preceq\sum_{j=0}^m
            (p_j+\rho (p_{\max(r-j,0)}-p_m))\Pi_j.
$$
Indeed for each initial projection $D_i=\Pi_{\le i}$ the sum $\sum_s G_s D_i G_s$ is supported on levels at least $r-i$ and bounded by $I$. The endpoint calculation therefore gives (2) with $B_*$ and with leading term $\|v\|_2^2$ instead of $(1+\rho p_r)\|v\|_2^2$. The coefficient at $j=r$ is $p_r+\rho(1-p_m)=1-(\gamma+o(1))/m$.

For the even indicators used in the deletion step, separate $(1-p_1)\Pi_0$ from $Q$ before the same calculation. The residual bound replaces $p_{\max(r-j,0)}$ by $p_{\max(r-j,1)}$, giving (3) with leading coefficient $1+o(1/m)$. On $v=\mathbf1_U$ of density $\alpha$ the separated term contributes at most
$$
        \rho(1-p_1)\|\mathbb E\,\mathbf1_U u_X\|^2\le2\alpha^2/m.
$$
This is absorbed by increasing the constant $C$ in (4). Thus the identical deletion step applies.

For equalization take $s_{ij}$ to be the mean of the retained weight conditional on exchanging $i,j$, counting removed edges as zero. The diagonal row sums are $(2+o(1))m$, and the Gram argument gives $S\succeq-4I$, now using vectors $(1,\sqrt\rho\, u_{K+i})$ at eligible indices. Solve the same system and **multiply** each retained weight exchanging $i,j$ by $1+a_i+a_j$. Again $\max_i |a_i|=o(1)$, so (5) and the upper bound in the theorem follow. The proof excluding lower payments applies without change.

The high-level Gram test is most effective when the vectors can be chosen almost opposite on the edges where the target changes. There is no requirement on their pairings at agreements.
