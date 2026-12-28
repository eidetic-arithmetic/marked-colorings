# A local expansion criterion on ordinary exchanges

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Signing costs](Signing-Costs.md#three-is-the-strict-threshold) · [Matching edge flows on bounded sets of points](Interior-Levels.md#matching-finitely-many-coordinates-on-the-agreements) · [Compactness](Interior-Levels.md#compactness-on-finitely-many-points)

## A criterion with no degree restriction

Let $h$ be any antipodal signing of the $m$-sets of $2m$ points. At a vertex $X$, mark the entries in the $m$ by $m$ array
$$
           (i,j)\longmapsto h(X-i+j),\qquad i\in X,\quad j\notin X,
$$
which differ from $h(X)$. Join marked entries when they share a row or column. Denote this ordinary graph by $L_X$. For a graph $L$ the gap convention in use is
$$
      \sum_{yz\in E(L)}(a_y-a_z)^2
                        \ge \lambda(L)\sum_y(a_y-\bar a)^2 .
$$
On the empty graph or a singleton regard this inequality as vacuous.

**Theorem.** Suppose $m\to\infty$ and a fixed $\eta>0$ satisfies both conditions.

1. With the possible exception of a fraction $O(1/m)$ of $(m-1)$-sets $K$, at least $\eta m$ of their one-point extensions have each color.
2. With the possible exception of a fraction $O(1/m)$ of the vertices $X$, $\lambda(L_X)\ge\eta m$.

Then $\tau(h)\to1$. Neither condition prescribes the global Johnson spectrum or requires finding long geodesics. The proof uses only ordinary exchanges.

Use $X,Y$ for a uniform directed Johnson edge, $\delta_f=[f(X)\ne f(Y)]$, and $P$ for normalized Johnson adjacency. Call a lower clique $K$ good when it satisfies the first condition.

### Extending a function from either color

Suppose signs $f$ satisfy
$$
             m\Pr(\delta_f=1,\ \delta_h=0)=O(1).
$$
For either color $s$ define $U_s=f$ on this color. At a vertex $X$ of the other color put $U_s(X)$ equal to the average of $f$ on its neighbors of color $s$, or zero for an empty list. Then
$$
           m\langle U_s,(I-P)U_s\rangle=O(1),\qquad
               \mathbb E (|U_s|-1)^2=o(1).                       \tag{1}
$$

Indeed the neighbors in the average form exactly the marked entries of $L_X$, and their ordinary Johnson adjacencies are its edges. Write $N$ for the number of middle vertices. The unnormalized sum of squared differences on edges inside color $s$ is $O(Nm)$. The sum on crossing edges is also $O(Nm)$, since for each $X$ of the other color the crossing sum at $X$ is bounded by the corresponding sum on $L_X$ divided by $\eta m$. Each ordinary edge occurs in at most $2(m-1)$ such lists, its number of common neighbors. The exceptional $X$ contribute at most $4m^2$ each.

On an edge $XY$ with both vertices of the other color and good lower clique $K=X\cap Y$, there are at least $\eta m$ common neighbors $Z$ of color $s$, by using extensions of $K$. Thus
$$
 |U_s(X)-U_s(Y)|^2\le\frac{2}{\eta m}
       \sum_Z \big((U_s(X)-f(Z))^2+(U_s(Y)-f(Z))^2\big).
$$
Each crossing edge can appear at most $2(m-1)$ times. Edges with exceptional $K$ form a fraction $O(1/m)$ of all edges since every lower clique supplies equally many. This finishes the energy bound.

All but $O(1/m)$ of the vertices have at least $m/2$ good lower cliques through them by incidence counting. Such a vertex of the other color has at least $\eta m^2/2$ neighbors of color $s$. On it each crossing difference in absolute value is at least $1-|U_s(X)|$, proving the second assertion.

### Equalizing the two colors on finite sets of points

There are symmetric weights $z$ vanishing on changes of $h$, between $1/4$ and $B_\eta$ on agreements, such that for every fixed degree $d$, for all sufficiently large $m$, and for every point $i$, color $s$ and degree-$d$ polynomial $F$ in point indicators,
$$
 \mathbb E z\mathbf1_{X\setminus Y=\{i\}}\mathbf1_{h(X)=s}F(X)
        =\tfrac12\mathbb E\mathbf1_{X\setminus Y=\{i\}}F(X).    \tag{2}
$$
The constant $B_\eta$ is independent of $d$. Here the right side deliberately gives equal mass to the colors.

We verify the [linear program for matching the flows](Interior-Levels.md#the-finite-linear-program). First, for a polynomial $F$ of fixed degree put $M=\mathbb E|F|$. The fourth moment estimate and interpolation give $\|F\|_2=O_d(M)$, hence $\mathbb E|F(X)-F(Y)|=o(M)$ by the eigenvalues. For most vertices $X$ the fraction of neighbors of color $s$ is at least $\eta-o(1)$, by the first condition and incidence counting. Consequently
$$
        \mathbb E\mathbf1_{h=s} [F]_+\ge\eta\mathbb E[F]_+-o(M) .  \tag{3}
$$
Indeed move the positive part to the neighboring vertex, average over the original vertex, and use Cauchy-Schwarz on the exceptional set. All these errors are uniform for fixed degree. The same estimate for an indicator of a fixed point pattern gives in the limit a lower bound of $\eta$ for the conditional probability of either color.

For each lower clique take tests $F_{i,s}(K+i)$, and write $F_i=F_{i,h_i}(K+i)$, $h_i=h(K+i)$, $d_i=m^{-1}\sum_{j\notin K+i}[h_i=h_j]$, $L=m+1$. As before $\mathbb E_*$ averages over uniform $K$ then uniform $i\notin K$. Set
$$
     u_0=\tfrac12\mathbb E_*\sum_s[F_{i,s}(K+i)]_+,\qquad
     v_0=\tfrac12\mathbb E_*\sum_s[-F_{i,s}(K+i)]_+,
$$
and $u=\mathbb E_*[F_i]_+$, $v=\mathbb E_*[-F_i]_+$. The left side for separation of the desired point from the interval of weights starting at $1/4$ is
$$
         u_0-v_0-\tfrac14\mathbb E_*d_i F_i .
$$
When positive it is at most $u_0$ and $v_0\le2u_0$, since $v\le2v_0$. Applying (3) with the indicator of $i\in X$ included in each test gives $u\ge 2\eta u_0-o(u_0+v_0)\ge\eta u_0$. Also
$$
                  \mathbb E_* d_i [F_i]_+\ge(\eta^2/4)u_0
$$
for large $m$. Indeed, on good $K$, $d_i\ge\eta-1/m$. The loss on exceptional $K$ is $o(u_0+v_0)$ by Cauchy-Schwarz on each test. For each fixed $i$, conditioning on $i\notin K$ increases the probability of exceptional $K$ by at most two, so the estimate remains uniform over the tests.

As in the threshold argument of the linear program, put
$$
     V=\mathbb E_K\frac1{Lm}\sum_{i<j:\ h_i=h_j}[F_i+F_j]_+ .
$$
Counting incidences at each threshold gives $V\ge \mathbb E_* d_i[F_i]_+-2\sqrt{2(V+u/m)v}$. Since $u\le2u_0$ and $v\le4u_0$, this forces $V\ge c_\eta u_0$ for some $c_\eta>0$ independent of $d$. Allowing the additional interval $[0,1/c_\eta]$ proves (2) by separation. Use these solutions for degrees increasing to infinity sufficiently slowly.

### Pricing the changes and taking the limit

Put additional weights $v$ on the crossing edges alone. Within each good lower clique give its crossing edges weight $Lm/(2n_+ n_-)$, where $n_+,n_-$ are the numbers of extensions of each color, and put zero elsewhere. Divide by the fraction of good cliques. Then $\mathbb E v=1$ and $v$ is bounded in terms of $\eta$. Under this measure the common lower clique is uniform among the good ones. Thus on any fixed set of points both endpoints have asymptotically the same fair independent bits. Indeed $K$ has this limiting distribution, and a specified point has probability $O_\eta(1/m)$ of being added at either end.

Take $w=z+(c/m)v$ with fixed $1<c<3$. Every point has payment $1/m+O(1/m^2)$ by (2), and $h$ pays $c/m$.

For even or odd signs $f$ with bounded $m\mathbb E w\delta_f$, apply (1) and [compactness on finitely many points](Interior-Levels.md#compactness-on-finitely-many-points) to $U_+$ and $U_-$, ordering the points by the sum of their scores. After passing to a subsequence their limits are sign functions $F_+,F_-$ on the fair countable cube. As before this means approximation by signs on the first $l$ points, with mean-square error tending to zero as first $m$, then $l$, increase. At vertices of color $s$ the approximation is directly to $f$. For $f$ of parity $\epsilon$ we have $U_-(X)=\epsilon U_+(\bar X)$, hence $F_-(x)=\epsilon F_+(-x)$.

Exactly as in [the limiting price calculation](Interior-Levels.md#the-limiting-price),
$$
       \liminf m\mathbb E w\delta_f
             \ge I_{\square}(F_+)+c\Pr(F_+\ne F_-).              \tag{4}
$$
Here the first term uses (2), which gives the unbiased conditional point flows on each of the two colors even if the original uniform law was biased on a pattern. The second term follows from the stated law of $v$ and the bounded endpoint densities. No independence of $h$ with the original point law is required.

For odd signs the limiting cost is at least one, with equality only at a signed point, as in that calculation. For even $f=1-2\mathbf1_A$ with $\Pr(A)\to a$ put $a_0=\Pr(F_+=-1)$. Then
$$
                         2\eta a_0\le a\le 2a_0 .
$$
Indeed by complementation $\Pr(A)=2\Pr(A,\ h=+)$, and (3) applies to every fixed point pattern used to approximate $F_+$. Thus the lower bound in (4) divided by $a$ tends to infinity for $a\downarrow0$ by the cube fourth moment estimate.

Apply the [deletion and exact equalization argument](Interior-Levels.md#obtaining-an-exact-common-minimum) with $K>2(B_\eta+2)$. The extra $O(1/m^2)$ in the starting point payments is absorbed in the uniform $o(1/m)$ error after deletion. The correction matrix on the remaining agreements has row sums bounded below by a positive multiple of $m$ by (2) and the bound on $z$. Thus all point costs can be made exactly $1/m$ with minimum $1/m$ and target cost at most $c/m$. Letting $c\downarrow1$ proves the theorem.

## The obstruction in a nearly balanced array

The second hypothesis may also be imposed **after discarding marked entries**, provided in total only a fraction $O(1/m)$ of all $Nm^2$ positions is discarded. To see this, use for $U_s(X)$ the average on the retained list only, and its mean zero convention on empty lists. Make the choices at complementary vertices correspond, using one of the two possible lists with smaller deletion count and its complement. The missed crossing edges add $O(Nm)$ to the unnormalized energy bound, within the allowance in (1). All subsequent estimates use the full crossing energy, including those edges.

Here is an explicit consequence. Suppose there is a sequence with $\tau(h)\ge3$ for all $m$ in the sequence, and all but $O(1/m)$ of the lower cliques have both color counts $m/2+o(m)$ uniformly. For every fixed $\xi>0$ we must have
$$
   m\Pr_X\{\text{the array }h(X-i+j)\text{ agrees with some }u_i v_j
                    \text{ on at least }(1-\xi)m^2\text{ cells}\}
                  \longrightarrow\infty ,                        \tag{5}
$$
where $u_i,v_j$ are signs. They may be required to have both signs on each side in numbers differing from $m/2$ by at most $\xi m$.

To prove this, suppose instead the arrays in (5) have probability $O(1/m)$ along a subsequence. Fix $0<\delta<1/20$ small compared with $\xi$. At $X$ remove rows and columns whose original marked counts are below $(1/2-\delta)m$. Rows correspond to lower cliques, columns to lower cliques by complementation. The total number of removed positions is $O(Nm)$. Except at $O_\delta(N/m)$ vertices at most $\delta m$ rows and columns in total were removed, by incidence counting. In the remaining matrix at every such vertex, each retained row and column has degree at least $b m$, $b=1/2-2\delta$.

We show that a gap below $\zeta m$ in its line graph forces the array in (5), if $\zeta>0$ is sufficiently small. First there is a nonempty subset $A$ of at most half the marked entries with line-graph boundary at most $2\sqrt\zeta\,m|A|$. Indeed take a mean-zero vector with Rayleigh quotient below $\zeta m$, subtract a median and use the positive or negative part with quotient still at most $\zeta m$. Such a part exists since the sum of the two energies does not increase, while the sum of their squares does not decrease. Call this nonnegative vector $a$. Sweep its squared values. The integral of the boundary is
$$
   \sum_{yz\in E}|a_y^2-a_z^2|
      \le(\sum_{yz\in E}(a_y-a_z)^2)^{1/2}
          (4m\sum_y a_y^2)^{1/2}\le 2\sqrt\zeta\,m\sum_y a_y^2 ,
$$
and the integral of the sizes is $\sum_y a_y^2$.

Give each retained row and column the majority label $A$ or $A^c$ of its marked entries. If their respective counts on one line are $a',b'$, its boundary contribution is $a'b'\ge(bm/2)\min(a',b')$. Thus the total number of exceptions to these labels, counting incidences, is at most
$$
                      u |A|,\qquad u=4\sqrt\zeta/b.
$$
Write $R,C$ for rows and columns labeled $A$. At least $(1-u)|A|$ entries of $A$ lie in $R\times C$. At most $u|A|$ marked entries lie in the two rectangles with unlike row and column labels. Thus
$$
       b m|R|\le|R||C|+u|A|,\qquad
       |R|\ge (1-u)|A|/m .
$$
It follows that $|C|\ge(b-u/(1-u))m$, and similarly for $R$ and for both opposite labels, since $|A^c|\ge|A|$. Each of these four sizes therefore differs from $m/2$ by at most $(2\delta+u/(1-u))m$.

Assign either label on the removed rows and columns. The union of the two like-label rectangles has size at most $(1/2+O(\delta+u))m^2$, while the retained number of marked entries is at least $(1-\delta)b m^2$. Only $O((\delta+u)m^2)$ entries need correction to obtain precisely those rectangles as the marked set, including all effects of the earlier removals. This is a product of row and column signs, with a possible reversal absorbed into one factor. Choosing $\delta$ and then $\zeta$ sufficiently small proves the claim. Thus outside $O_\xi(N/m)$ exceptions the trimmed arrays have the required gap. The theorem gives a contradiction, proving (5).

## A larger allowance for exceptions

The theorem and its trimmed variant both hold with every exceptional proportion $O(1/m)$ enlarged to $o((\log m)/m)$. In (5) one may accordingly replace the prefactor $m$ by $m/\log m$ and enlarge the exceptional proportion in its hypothesis the same way. The proof uses [the bounded energy approximation](Sublog-Signings.md#a-bounded-energy-approximation).

Write all exceptional proportions as $O(D/m)$ where $1\le D=o(\log m)$. The construction (2) is unchanged since its exceptional proportions need only tend to zero. In (1) we now have $m\mathcal E(U_s)=O(D)$ and $\mathbb E(|U_s|-1)^2=O(D/m)$, where $\mathcal E$ is the ordinary Dirichlet form. Thus $F_s=\operatorname{sign}(U_s)$ has $I(F_s)=O(D)$ and agrees exactly with $f$ on color $s$.

We verify the directional inequality (17) of the growing-window proof. Use its notation, $F=F_s$, $u(X)=\Pr_{P_i}(\delta_F=1\mid X)$ and $p=\mathbb E u=p_i(F)$. Then $\mathcal E(u)=O(D/m)$, $\mathbb E u(1-u)=O(D/m)$ and $\mathbb E_{P_i}|\delta_F-u(X)|=O(D/m)$ as there. We claim
$$
           \mathbb E u\mathbf1_{h=s}\ge (\eta/2)p-O_\eta(D/m).
$$
Replace $u$ by $u^2$ at cost $O(D/m)$. Moving $u^2$ across a uniform ordinary edge has mean absolute cost $O(\sqrt{pD/m})$ by Cauchy-Schwarz on the difference of squares. But $P\mathbf1_{h=s}(X)\ge\eta-O(1/m)-e(X)$ with $0\le e\le1$ and $\mathbb E e=O(D/m)$, using the fraction of exceptional lower cliques at $X$. Thus after moving $u^2$, the lower bound is $\eta p-O(\sqrt{pD/m}+D/m)$ as required.

For a fixed $i$, the fraction of $X$ with $s_i(X)=\Pr_{P_i}(\delta_h=0\mid X)<\eta-1/m$ is $O(D/m)$. For $i\in X$ this uses the lower clique $X-i$ and for $i\notin X$ use complementation. Consequently
$$
 \Pr_{P_i}(\delta_f=1,\delta_h=0)
    \ge \Pr_{P_i}(\delta_F=1,h(X)=h(Y)=s)
    \ge c_\eta p-O_\eta(D/m).
$$
This is precisely the directional estimate needed for the bounded energy approximation. Apply it to both signs, obtaining (18) of that proof. All limiting and deletion arguments above now apply with the same bounded weights.

## A common cut across the blocked comparisons

There is a global alternative to the second hypothesis, retaining only the first one with exceptional proportion $o((\log m)/m)$. For the high color $H$ divide its vertices into $A,B$. Put $b_1(A,B)=\Pr(X\in A,Y\in B)$ on the uniform directed edge. On a uniform directed pair $X,Z$ at distance two put
$$
 b_2^*(A,B)=\Pr\big(X\in A,\ Z\in B,
              \ \text{all four common neighbors are low}\big).
$$
These are precisely the blocked two-step comparisons running across this division of the high vertices.

**Theorem.** If every sequence of such divisions with $b_1=O(1/m)$ satisfies $b_2^*=o((\log m)/m)$, then $\tau(h)\to1$. In particular, along a sequence with $\tau(h)\ge3$, for some constants $C,c>0$ and all sufficiently large $m$ there is a single partition with
$$
              b_1(A,B)\le C/m,\qquad
              b_2^*(A,B)\ge c(\log m)/m.                        \tag{6}
$$
The cut on the high sets is the same in both estimates. The impossibility of finding a long path alone is not assumed to give (6).

For the proof let $f$ have bounded normalized payment and take its division into signs within the high color. Then $b_1=O(1/m)$. Let $X,Y,Z$ follow the ordinary stationary two-step walk. On $X\in A$, $Z\in B$ with $Y$ high, at least one of the steps crosses the division, so the probability is $O(1/m)$. Given endpoints at distance two the intermediate is uniform on the four common neighbors. Hence having such endpoints with **any** high common neighbor has probability $O(1/m)$ by a factor of four. Endpoints at distance one also contribute $O(1/m)$ by symmetry. Thus the full probability $\Pr(X\in A,Z\in B)$ is $o((\log m)/m)$ by the hypothesis on the blocked comparisons.

The full two-step probability is exactly
$$
                      \mathbb E (P\mathbf1_A)(P\mathbf1_B).
$$
For each low vertex $Y$, the sum of the squared errors of its high-neighbor average on all crossing edges there, divided by $m^2$, is
$$
            4\frac{(P\mathbf1_A)(Y)(P\mathbf1_B)(Y)}
                     {(P\mathbf1_H)(Y)}
$$
with zero for an empty list. The denominator is bounded below by $\eta/2$ outside a fraction $o((\log m)/m)$ of vertices by the good lower cliques. Thus the normalized crossing energy is $o((\log m)/m)$. The identical argument works for the other color by complementation. The extension across edges of the opposite color, as well as the rounding, directional estimate and bounded energy approximation in the preceding sections, now go through without using the graph $L_X$. The limiting argument proves the theorem.

For the quantitative consequence, if there were no such constants one could pass to a subsequence on which for every division with $m b_1\le j$ one has $m b_2^*<(\log m)/j$ at its $j$-th member. This satisfies the hypothesis of the theorem on that subsequence, a contradiction.

## Independent random signs with unequal probabilities

Fix $0<\theta\le1/2$. On one representative of each complementary
pair independently choose a sign with probability of either value
at least $\theta$. The probabilities may vary arbitrarily between
pairs. With probability tending to one the following holds uniformly.
Changing the signs on at most $u_m\binom{2m}m$ vertices in any
antipodal way still gives price $1+o(1)$ whenever
$u_m=o((\log m)/m)$ is fixed in advance. This includes adding
independent noise of fixed positive rate below one half to any
initial antipodal signing, followed by adversarial changes.

We use the following elementary gap test on the marked array. If
each row has at least $\delta m$ marks and every two rows have at
least $\delta m$ common marked columns, its line graph has gap at
least $c_\delta m$. Write $a_{ij}$ for a value at a mark, $r_i$
for the mean on row $i$, and $R,C$ for the sums of squared edge
differences on rows and columns respectively. Then
$$
        D=\sum_{ij}(a_{ij}-r_i)^2\le R/(\delta m)
$$
summing just on marks. For two rows $i,l$, compare $r_i,r_l$
through a common column $j$. Bound the square of the difference
by three times the sum of the three squares along the comparison,
then average over all common columns. Summing over row pairs gives
$$
       \sum_{i<l}(r_i-r_l)^2\le\frac3{\delta m}(mD+C).
$$
Using the unweighted mean of the $r_i$ as the common center, the
total variance sum on marks is at most $D+\sum_{i<l}(r_i-r_l)^2$,
since each row has at most $m$ entries. This proves the test.

For large $m$ the entries at any one vertex and its neighbors use
distinct complementary pairs by distance. Conditional on its sign,
mark probabilities are independent and at least $\theta$. Even
without conditioning, the signs in any one lower clique are
independent. Except with probability $\exp(-\Omega_\theta(m))$
on each array, each of its two colors has at least
$\theta^2m/2$ common columns on every row pair, by the binomial
lower-tail bound and a union bound. The analogous lower-clique
property holds with the same probability estimate. Consequently
with probability tending to one both exceptional fractions are
$o(1/m)$ by Markov's inequality.

Each changed sign affects $m$ lower cliques, and appears in $m^2$
neighbor arrays. By incidence counting only $O_\theta(u_m)$ of
the lower cliques can lose more than $\theta^2m/8$ entries of one
color. Likewise only $O_\theta(u_m)$ of the arrays have more than
$\delta m^2$ changes, for any fixed $\delta>0$ depending on $\theta$.
In each other array discard every row with more than
$\theta^2 m/8$ changes. Take $\delta$ small enough that at least
half the rows remain. The preceding gap proof works on these
remaining rows with a factor two in the variance estimate.
Every remaining pair still has at least $\theta^2m/4$ common
columns in **each** color, so the sign at the center is immaterial.
The total discarded fraction is $O_\theta(u_m)+o(1/m)$. Apply the
trimmed theorem with the enlarged allowance for exceptions.
Uniformity follows by taking a sequence of worst permitted changes.
