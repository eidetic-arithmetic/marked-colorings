# Signing prices from an interior Johnson level

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[The signing test](Signing-Costs.md#three-is-the-strict-threshold) · [Reversed degree bounds](Harmonic-Signings.md#reversed-degree-bounds) · [Fourth moments](Harmonic-Signings.md#fourth-moments-on-the-slice)

## The theorem

Let $m\to\infty$ and let $h$ be an antipodal signing of the $m$-sets of $n=2m$ points. Use signs $\pm1$. Write $P$ for normalized Johnson adjacency, $V_j$ for the $j$-th Johnson level and
$$
         p_j=1-j(2m+1-j)/m^2
$$
for its eigenvalue. Use uniform probability and its $L^2$ norm, with $X,Y$ a uniform directed edge. Write
$$
  \delta_f=[f(X)\ne f(Y)],\qquad I(f)=m\mathbb E\delta_f,
    \qquad \bar p=\langle h,Ph\rangle.
$$

**Theorem.** Suppose for some fixed $\alpha>0$ and cutoffs $r\ge\alpha m$ that
$$
             h\in V_{\ge r},\qquad p_r-\bar p=O(1/m).             \tag{1}
$$
Then $\tau(h)\to1$. In particular this holds at **every single Johnson level of degree at least a fixed positive fraction of $m$**, and for every bounded-width band in this range. The second condition is equivalently $I(h)=r(2m+1-r)/(2m)+O(1)$.

We prove this using only ordinary comparisons. First we put bounded positive weights on the agreements of $h$ to match the full neighbor flow on all fixed sets of coordinates, separately at each color. A signing of sufficiently low cost has a limit represented by a function of countably many fair bits and the color $h$. The limiting inequality singles out the point functions. A deletion argument then excludes even a tiny improvement over a point.

## Matching finitely many coordinates on the agreements

For an edge written $X=K+i$, $Y=K+j$, $|K|=m-1$, the removed index is $i$. Fix any integer $d$. For all sufficiently large $m$ there are symmetric weights $z$ with
$$
    z=0 \text{ on changes of }h,\qquad
             1/4\le z\le B_\alpha \text{ on agreements}           \tag{2}
$$
and
$$
 \mathbb E[(z(X,Y)-1)\mathbf1_{X\setminus Y=\{i\}}
        \mathbf1_{h(X)=c}F(X)]=0                                 \tag{3}
$$
for every $i$, both colors $c$ and all polynomials $F$ of degree at most $d$ in the point indicators. **The bound $B_\alpha$ is independent of $d$.** The threshold on $m$ may depend on $d$. We may therefore take a sequence of such weights for which (3) eventually holds at each fixed degree. This construction uses just $h\in V_{\ge r}$ and $r\ge\alpha m$.

### An estimate for one direction

Let $P_i$ average the $m$ exchanges involving $i$ at each vertex. It is symmetric, and preserves the Johnson levels since
$$
    mP_i=\sum_{j\ne i} T_{ij}-(m-1)I,
$$
where $T_{ij}$ exchanges the two points in a function. Multiplication by $\chi_i(X)=2[i\in X]-1$ sends level $l$ into levels $l\pm1$. Since $P_i=m(P-\chi_i P\chi_i)/2$, taking quadratic forms on level $l$ gives
$$
        \|P_i|_{V_l}\|\le(m-l+1)/m.                              \tag{4}
$$
Indeed the bound is $m/2$ times the larger adjacent eigenvalue difference, with nonexistent levels omitted.

Take any real polynomial $F$ of fixed degree, multiplied by the indicator of $i\in X$ if needed. Write $M=\mathbb E|F|$ on the whole layer, $F_+=[F]_+$, and
$$
           s_i(X)=\Pr_{Y\sim P_i(X,\cdot)}(h(X)=h(Y)).
$$
We claim uniformly in these choices that
$$
\begin{aligned}
 \mathbb E\,\mathbf1_{h=c} F_+ &= \tfrac12\mathbb E F_+ +o(M),\\
 \mathbb E\,\mathbf1_{h=c} F_+ s_i &\ge
                          \tfrac\alpha4\mathbb E F_+ -o(M).       \tag{5}
\end{aligned}
$$

For the proof, $\|F\|_2=O_d(M)$ by the [fourth moment bound](Harmonic-Signings.md#fourth-moments-on-the-slice) and interpolation. Also
$$
 \langle F,(I-P)F\rangle=O_d(M^2/m),\qquad
 \langle F,(I-P_i^2)F\rangle=O_d(M^2/m).                         \tag{6}
$$
The first bound follows from the eigenvalues. For the second, two successive $i$ exchanges give a loop with probability $1/m$, otherwise a uniform exchange among the remaining $2m-1$ points, fixing the membership of $i$. On either conditional slice a degree-$d$ polynomial has normalized Dirichlet form at most $O_d(1/m)$ times its mean square. Indeed on the $k$-sets of $N$ points the unnormalized Johnson Laplacian has eigenvalues $j(N+1-j)$ on the degree levels, by the same monomial calculation as on the middle layer. Here $k=m$ or $m-1$, $N=2m-1$.

By the Lipschitz contraction of the first form in (6), the projection of $F_+$ onto levels at least $r$ has norm $O_d(M/\sqrt m)$. Since $P_i$ preserves levels, $\mathbb E h F_+$ and $\mathbb E (P_i h)F_+$ are $o(M)$. This gives the first line of (5) and controls the linear terms when expanding the second.

For the product term take $a=\sqrt{F_+}$ and $b=P_i a$. The elementary square-root inequality $(\sqrt{u_+}-\sqrt{v_+})^2\le|u-v|$ and (6) give
$$
       \langle a,(I-P)a\rangle=O_d(M/\sqrt m),\qquad
       \|a\|_2^2-\|b\|_2^2=O_d(M/\sqrt m).
$$
On a uniform $P_i$ step the mean square of $a(X)-b(Y)$ is the second difference. Thus
$$
 \mathbb E_{P_i} F_+(X)h(X)h(Y)
       =\langle ha,P_i(hb)\rangle +o(M).
$$
Both $a,b$ are within $o(\sqrt M)$ in $L^2$ of their projections onto levels up to $\lfloor m^{3/4}\rfloor$, by the first form and level preservation. Multiplying those projections by $h$ puts them in degrees at least $r-\lfloor m^{3/4}\rfloor$, since a product of two polynomials of total degree below $r$ is orthogonal to $h$. Equation (4) now gives
$$
         |\langle ha,P_i(hb)\rangle|
                   \le(1-\alpha)\mathbb E F_+ +o(M).
$$
Expanding $\mathbf1_{h(X)=c}\mathbf1_{h(X)=h(Y)}$ as $(1+c h(X)+c h(Y)+h(X)h(Y))/4$ proves the second line of (5).

### The finite linear program

Take a uniform $(m-1)$-set $K$, write $L=m+1$ and index by $i\notin K$. Put $h_i=h(K+i)$,
$$
       F_i=F_{i,h_i}(K+i),\qquad
       d_i=\frac1m\sum_{j\notin K+i}[h_i=h_j],
$$
with arbitrary test polynomials $F_{i,c}$ of degree at most $d$. In this paragraph $\mathbb E_*$ means averaging over $K$ and then uniform $i\notin K$.

On an agreeing pair start with weight $1/4$ and allow any additional amount in $[0,B]$. Each such unordered pair belongs to a unique lower clique $K$. By separating the linear image of these intervals from the desired equalities (3), it suffices that
$$
      \mathbb E_* (1-d_i/4) F_i\ \le\
        B V,\qquad
      V=\mathbb E_K\frac1{Lm}\sum_{i<j:\ h_i=h_j}[F_i+F_j]_+.     \tag{7}
$$
Indeed a linear combination of the constraints gives exactly the indicated tests, and the support function of the adjustable part is the right side.

Put $u=\mathbb E_*[F_i]_+$, $v=\mathbb E_*[-F_i]_+$. When the left side of (7) is positive, $v\le2u$. Apply (5) on both colors, including $\mathbf1_{i\in X}$ in each test. Conditional on $i$, $K+i$ is uniform given $i\in X$. The first estimate applied to both signs bounds the total of the mean absolute values of the unmasked tests by a fixed multiple of $u+v$ with the same averaging convention. Thus the errors in the second estimate sum to $o(u+v)$, and for large $m$ we have
$$
                    \mathbb E_* d_i[F_i]_+\ \ge\ (\alpha/4)u.     \tag{8}
$$

At each threshold $t>0$ replace $F_i$ by $1,-1,0$ according as $F_i>t$, $F_i<-t$, or neither. Write $p,q$ for the fractions of $1,-1$ in the clique. The positive parts of pair sums integrate correctly, including when the signs differ. Use $\int$ for the integral in $t$ and the average over $K$. We have $\int p=u$, $\int q=v$, and
$$
       V\ge\tfrac12\int p^2-u/m,\qquad
       V\ge\mathbb E_* d_i[F_i]_+-2\int p q .
$$
For the first inequality count ordered pairs of positive indices of the same color, dropping the diagonal. For the second count all agreements incident to positive indices with multiplicity, losing only their pairs to negative indices. By Cauchy-Schwarz, $\int pq\le\sqrt{2(V+u/m)v}$. Consequently $V\ge(\alpha/4)u-4\sqrt{(V+u/m)u}$, forcing $V\ge(\alpha/64)^2u$ for large $m$. This proves (7) and (2) with $B_\alpha=1/4+(64/\alpha)^2$.

## The form of any bounded-cost signing

Let $H$ be multiplication by $h$. Take $f$ sign-valued, either even or odd under complementation, and suppose
$$
              m\mathbb E z\delta_f=O(1).                          \tag{9}
$$
Put $g=hf$. On agreements of $h$, $f$ and $g$ make exactly the same changes.

For $v=f,g$, the lower bound in (2) implies
$$
  0\le1+\bar p-\langle v,(P+HPH)v\rangle=O(1/m).
$$
Indeed the expression is four times the probability of a change of $v$ on an agreement of $h$. By (1) and the [reversed degree bound](Harmonic-Signings.md#reversed-degree-bounds),
$$
       \sum_j D_j\|\Pi_j v\|_2^2=O(1/m),\qquad
       D_j=\begin{cases}
          2j(r-j)/m^2,&j\le r,\\
          p_r-p_j,&j\ge r.
       \end{cases}                                                \tag{10}
$$
These are $1+p_r-p_j-p_{\max(r-j,0)}$, all nonnegative.

Write $a=\Pi_{\le r/3}f$, $b=\Pi_{\le r/3}g$. Then
$$
    \sum_j j(\|\Pi_j a\|_2^2+\|\Pi_j b\|_2^2)=O(1).
$$
Also for $j>r/3$ we have $|p_j-p_r|\le C_\alpha D_j$. Thus
$$
 \langle f,Pf\rangle=p_r+(1-p_r)\|a\|_2^2+O(1/m),
$$
and similarly for $g,b$. Adding gives $\|a\|_2^2+\|b\|_2^2=1+O(1/m)$, since $1-p_r$ is bounded below. The subspaces $V_{\le r/3}$ and $H V_{\le r/3}$ are orthogonal. Therefore
$$
      \|f-a-hb\|_2^2=O(1/m),\qquad
      I(f)/I(h)=\|b\|_2^2+O(1/m).                                \tag{11}
$$

Both $a+b$ and $a-b$ are close in mean square to signs. In fact for $U=a+c b$, $c=\pm1$, (11) gives $\mathbb E\mathbf1_{h=c}(|U|-1)^2=O(1/m)$. We have $\mathbb E h U^2=0$ by the degree bound, and $\mathbb E h |U|=o(1)$ since $\langle |U|,(I-P)|U|\rangle\le\langle U,(I-P)U\rangle=O(1/m)$ controls the projection onto degrees at least $r$. Hence $\mathbb E(|U|-1)^2=o(1)$.

### Compactness on finitely many points

We give the details needed to pass from (11) to a limit on fair independent signs. Let $U=a+b$ and $F_m=\operatorname{sign}(U)$, reading zeros arbitrarily. Thus
$$
        \|F_m-U\|_2=o(1),\qquad
             m\langle U,(I-P)U\rangle=O(1).
$$
After permuting points there are approximations of $F_m$ by functions of the first $l$ points with error tending to zero as first $m$, then $l$, tend to infinity.

To see this, put $A_{ij}=\|U-T_{ij}U\|_2^2$ and $A_i=n^{-1}\sum_j A_{ij}$. Then $\sum_i A_i=O(1)$ by the exchange count. Order points by decreasing $A_i$. For distinct $i,j>l$, $A_{ij}=O(1/l)$, using $(ij)=(ik)(jk)(ik)$, the triangle inequality and averaging in $k$. Let $V=\phi(U)$, where $\phi$ is Lipschitz and is $1$ above $1/2$, $-1$ below $-1/2$, linear between. Then $\|V-F_m\|_2=o(1)$, and $m\langle V,(I-P)V\rangle=O(1)$. Moreover
$$
       \Pr(V\ne T_{ij}V)\le
       2\Pr(|U|<1/2)+\Pr(|U-T_{ij}U|\ge1)=o(1)+O(1/l).
$$

Fix $J$. The [uniform fourth moment bound](Harmonic-Signings.md#fourth-moments-on-the-slice) and Hölder, by testing against unit vectors of degrees at most $J$, give
$$
 \|(I-T_{ij})\Pi_{\le J}V\|_2^2
     \le C_J(o(1)+O(1/l))^{1/2}\|(I-T_{ij})V\|_2^2.
$$
On each fiber fixing the first $l$ coordinates the unnormalized Johnson gap is $n-l$ if the fiber is nontrivial. The conditional variance of $\Pi_{\le J}V$, averaged over the fibers, is therefore at most
$$
  \frac{1}{2(n-l)}\sum_{i<j:\ i,j>l}
         \|(I-T_{ij})\Pi_{\le J}V\|_2^2
        \le C'_J(o(1)+O(1/l))^{1/2}.
$$
The squared norm of $V$ in higher degrees is $O(1/J)$ by its energy bound. Taking $J$ large and then $l$ large proves the approximation assertion.

For each fixed $l$ the distribution of the first $l$ membership signs tends to that of independent fair signs. Take a subsequence on which every conditional expectation of $F_m$ on those coordinates converges, for every fixed $l$. The limits are consistent and form a bounded martingale on the countable product cube. The approximation just proved shows its limit $F$ has norm one and hence takes values $\pm1$. Equivalently there are sign functions $F^{(l)}$ of the first $l$ bits such that
$$
 \lim_{l\to\infty}\limsup_m\Pr(F_m\ne F^{(l)})=0,\qquad
          \lim_{l\to\infty}\Pr(F\ne F^{(l)})=0.
$$
One can take the signs of the limiting conditional expectations.

Write $\epsilon=1$ for even $f$ and $\epsilon=-1$ for odd $f$. By parity $a-b$ is $\epsilon U(\bar X)$. The two limiting sign functions are thus
$$
                 F_+(x)=F(x),\qquad F_-(x)=\epsilon F(-x).
$$
Equation (11) shows $f(X)$ is approximated in probability by using $F^{(l)}$ on the high color and $\epsilon F^{(l)}$ on reversed point bits on the low color, with the same order of limits. For fixed $l$ the sign $h$ is exactly unbiased conditional on the first $l$ points for large $m$, since $h\perp V_{\le l}$. Also (11) gives
$$
           \lim_m I(f)/I(h)=\Pr(F_+(x)\ne F_-(x)),                \tag{12}
$$
since $b$ is close to half the difference of the two approximations in $L^2$ on the whole slice.

### The limiting price

Fix $1<c<3$ and take
$$
         t=c/I(h),\qquad w=t+(1-t)z .
$$
For all large $m$ this is nonnegative, since $I(h)$ has order $m$. Every point costs $1/m$ by (3), using symmetry of the weights to count both directions of a point exchange. The target costs $c/m$.

Whenever $m\mathbb E w\delta_f$ stays bounded, (9) holds, so take the subsequence and permutations just obtained. Let
$$
  I_{\square}(F)=\sum_i\Pr(F(x)\ne F(x^{(i)})),
$$
where $x^{(i)}$ reverses coordinate $i$. Then
$$
 \liminf_m m\mathbb E w\delta_f
     \ge I_{\square}(F)+c\Pr(F_+(x)\ne F_-(x)).                   \tag{13}
$$

To verify the first term, fix a finite number $k$ of coordinates to count. For each $i\le k$ the measure $m z\delta_i$ on directed edges has total one. Under it, the two colors agree. The law of $h(X)$ and any fixed $l\ge k$ point bits of $X$ tends to independent fair bits, and the corresponding bits of $Y$ are obtained by reversing just bit $i$, with probability tending to one. Indeed for $i$ leaving $X$ this follows from (3) on each pattern, with conditional balance of $h$. The case of $i$ entering follows by reversing the edge. The possibility of also exchanging another of these $l$ points contributes $O(B_\alpha l/m)$ by (2).

The marginal of either endpoint under this measure is bounded by $B_\alpha$ times the uniform law because a fraction $1/m$ of the neighbors exchange $i$. Thus replacing $f$ by the finite-coordinate approximations incurs error tending to zero for fixed $k$ as first $m$, then $l$, increase. The payment on edges exchanging $i$ therefore tends to the average of the two corresponding cube influences of $F_+,F_-$, which are equal. Edges exchanging two of the first $k$ points have total normalized weight $O(B_\alpha k^2/m)$, so there is no limiting double count. Now let $k$ increase. The term from $t$ is exactly (12) times $c$, proving (13).

For an odd $f$, the right side of (13) is at least one, **with equality only when $F$ is a point sign or its negative**. Indeed by the ordinary Walsh expansion on the countable product,
$$
     I_{\square}(F)=\sum_S |S|\widehat F(S)^2
           \ge\sum_{|S|\ {\rm odd}}\widehat F(S)^2
           =\Pr(F(x)\ne F(-x)).
$$
Since $F_-=-F(-x)$, equality in the price bound requires $F$ antipodal and supported in degree one. For a sign-valued linear form the product of any two distinct coefficients is zero by expanding $\mathbb E F^2 x_i x_j=0$. The identities follow first on finite expansions and then by $L^2$ convergence.

For even $f=1-2\mathbf1_A$ with $\Pr(A)\to a_0$, we have $\Pr(F=-1)=a_0$ by conditional balance. In particular the lower bound in (13) divided by $a_0$ tends uniformly to infinity as $a_0\downarrow0$. For any fixed $J$ the squared norm of the projection of $\mathbf1_{F=-1}$ onto degrees up to $J$ is at most $C_J a_0^{3/2}$ by Hölder and the independent-sign fourth moment inequality. This inequality holds also for the product cube by finite approximation. Hence
$$
       I_{\square}(F)\ge4(J+1)(a_0-C_J a_0^{3/2}).
$$

## Obtaining an exact common minimum

Choose $K>2(B_\alpha+2)$. By the last bound, fix $\delta>0$ small enough that $I_{\square}(F)>2K a_0$ whenever $0<a_0\le2\delta$ and $\Pr(F=-1)=a_0$.

Starting with the full graph, delete any nonempty complement-invariant $A$ of density at most $\delta$ from the current set $G$ if
$$
      m\mathbb E w(X,Y)\mathbf1_A(X)\mathbf1_{G\setminus A}(Y)
                        \le K\Pr(A).
$$
Use the original measure throughout. The union $U$ of all deleted sets at any stage satisfies the same bound for its entire outgoing boundary by addition. It cannot have any subsequential limiting density in $(0,2\delta]$, by applying (13) to $1-2\mathbf1_U$ on such a subsequence. Since the individual deletions have density at most $\delta$, no first crossing of $\delta$ is possible for large $m$. When deletion stops, $\Pr(U)=o(1)$.

Restrict $w$ to the remaining $G$. Every point still costs $1/m-o(1/m)$, uniformly, since the weights are bounded and a $1/m$ fraction of every vertex's neighbors exchange any given point. Equalize the prices by a correction on retained agreements. In detail, let $s_{ij}$ be the fraction of all exchanges of $i,j$ which are retained and agree in $h$. Use the symmetric matrix $S=(s_{ij})$ of zero diagonal and let $D$ contain its row sums. Then $D\succeq c_\alpha mI$ for some $c_\alpha>0$, since before deletion the weights $z$ gave every point cost $1/m$ with maximum $B_\alpha$, and the loss in each point cost of $z$ is $o(1/m)$. Also $S\succeq-2I$ by the [clique Gram calculation](Harmonic-Signings.md#making-point-costs-exactly-equal). If the current point payments are $a_i$, solve
$$
                (D+S)b=\big(m(n-1)(1/m-a_i)\big)_i .
$$
The right side is uniformly $o(m)$, hence $\|b\|_2=o(\sqrt m)$ and then each row gives $\max|b_i|=o(1)$. Add $b_i+b_j$ on each retained agreeing exchange of $i,j$. The new weights $w'$ on the remaining graph satisfy
$$
          w'\ge(1-o(1))w,\qquad w'\le B_\alpha+1.
$$
Here the first bound uses the positive lower bound in (2), and changes of $h$ are unmodified. Since every pair is exchanged with probability $1/[m(n-1)]$, every point has payment exactly $1/m$.

If a cheaper antipodal $f$ exists along a subsequence, extend it across $U$ by any point function. Its old normalized payment $m\mathbb E w\delta_f$ is at most $1+o(1)$ because the interior of $U$ costs $O(\Pr(U))$ after normalization and the two directions of the boundary cost at most $2K\Pr(U)$. Apply (13) to a further subsequence. Equality forces $F$ to be a signed point function, and then $F_+=F_-$, so $f$ is close to a point or its reversal on the full layer.

The set $A$ where it differs from that signed point on the remaining graph is nonempty, complement-invariant and of density $o(1)$. Lower payment requires its outgoing boundary to cost less than twice the part involving exchanges of that point. The latter part costs at most $(B_\alpha+1)\Pr(A)/m$ by the weight bound. But the boundary costs more than $(1-o(1))K\Pr(A)/m$ by the stopping rule. This is impossible.

Thus every point attains the minimum $1/m$ and the target costs at most $c/m$ for all sufficiently large $m$. We may take each fixed $c>1$ arbitrarily close to one, proving the theorem.

## Stability under changes of the signing

The same conclusion holds under a one-sided change of the agreement graph. Let $h_0$ be any reference sign function satisfying (1), with its own mean $\bar p_0$. It need not be antipodal. Let $h$ be antipodal and suppose
$$
       m\Pr(\delta_{h_0}=0,\ \delta_h=1)=O(1),
              \qquad I(h)/I(h_0)\longrightarrow1.                 \tag{14}
$$
Then **$\tau(h)\to1$**. In particular, a perturbation $h=h_0 q$ by any signs $q$ with $I(q)=O(1)$ is allowed when $h$ is antipodal. This includes arbitrary changes on sets of density $O(1/m)$, subject to antipodality.

Here are the details of the transfer. The bounded-cost analysis through (11) uses sign values and the spectral condition on the reference. It does not require parity. It applies whenever $m\Pr(\delta_{h_0}=0,\delta_f=1)=O(1)$, using $h_0$ in place of $h$. For $f=h$, (14) gives $\|b\|_2^2\to1$ and $\|a\|_2^2\to0$ in (11). Therefore $q=h_0h$ is within $o(1)$ in $L^2$ of $b$ with $m\langle b,(I-P)b\rangle=O(1)$. The compactness argument shows that $q$ can be approximated arbitrarily well by sign functions of bounded numbers of points, with the bound depending on the accuracy but independent of $m$.

Equations (2) and (3) can now be imposed directly on the agreements of $h$. To justify (5), replace $h$ by $h_0 Q$ for a sign function $Q$ of a bounded number of points approximating $q$. For fixed such a bound the product $h_0 Q$ is supported in levels at least $r-\deg Q$, so (5) holds with $\alpha/2$ in place of $\alpha$. Replacing it back by $h$ changes either left side by at most $2\|F\|_2\Pr(q\ne Q)^{1/2}$, since both endpoints of a uniform $P_i$ step are uniform. For each fixed degree of the tests, take the approximation error arbitrarily small after taking the large-$m$ limit. This proves (5) for $h$ with $\alpha/2$, sufficient for the same linear program. It also shows that $h$ is asymptotically unbiased conditional on any fixed number of points, uniformly in their choice, by the exact conditional balance of $h_0 Q$.

For a signing $f$ satisfying (9) for these new weights, $m\Pr(\delta_{h_0}=0,\delta_f=1)=O(1)$ by (14) and (2). Apply (11) with the reference $h_0$. Both $a+b$ and $a-b$ are approximated by signs of finitely many points as before, using the compactness argument twice if necessary. Arrange the approximations for these two functions and $q$ jointly, ordering the points by the sum of their three $A_i$ scores in the compactness proof. Thus there are limiting sign functions $U_+,U_-,Q$ on the fair product cube. The sign $f$ is approximated by $U_+$ or $U_-$ according to the sign of $h_0$, in the finite-coordinate sense of the preceding proof. Relative to $h$ the limiting signs become
$$
             F_+(x)=U_{Q(x)}(x),\qquad F_-(x)=U_{-Q(x)}(x).
$$
Indeed $h_0=h q$. These formulas and all convergence statements can first be read on the finite-coordinate approximations and then in the limit. Since the joint law of $h$ and any fixed number of point signs tends to independent fair signs, complementing the approximations for $f$ gives $F_-(x)=\epsilon F_+(-x)$ almost surely when $f$ has parity $\epsilon$. More explicitly, the mean error after complementation is the same before complementation, so the limiting probability of violating the relation is zero.

The two labels have merely been interchanged on a subset of the fair cube. Thus their probability of disagreement is unchanged. Equation (11) for the reference and $I(h)/I(h_0)\to1$ give exactly (12) in the new labels. The proof of (13) uses only this relation, the conditional point laws, (2) and (3). The final deletion and equalization therefore apply verbatim.
