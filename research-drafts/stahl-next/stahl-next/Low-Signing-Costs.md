# Uniform weights and concentration on pair parities

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[The signing test](Signing-Costs.md#three-is-the-strict-threshold) · [High-level tests](Harmonic-Signings.md)

On the $m$-sets of $2m$ points let $X,Y$ be a uniform directed Johnson edge. Write $e=X\triangle Y$ for the exchanged pair. For signs $h$ put
$$
 I(h)=m\Pr(h(X)\ne h(Y)),\qquad
 V(h)=m\mathbb E\operatorname{Var}([h(X)\ne h(Y)]\mid e).
$$
Here $I$ is also the expected number of changes along a uniformly chosen shortest path to a complement.

**Theorem.** There are absolute constants $c,\epsilon>0$ such that for all $m\ge3$ and all antipodal signings,
$$
               \tau(h)\le I(h)-cV(h),\qquad
            I(h)\le3+\epsilon\quad\Longrightarrow\quad\tau(h)<3 .
$$
If $I(h)$ remains bounded and $V(h)\to0$ as $m\to\infty$, then $\tau(h)\to1$.

## Uniform stability

There is an absolute $c>0$ such that any symmetric weights $w$ with
$$
 |w-1|\le c,\qquad \mathbb E w\delta_i=1/m\quad(\text{all }i)
$$
give a common minimum for the point functions. Here and below $\delta_f=[f(X)\ne f(Y)]$. The statement does not require weights to be constant within exchange pairs.

Indeed otherwise take $c\to0$ with $f$ a cheaper antipodal signing. Then $I(f)\le1+o(1)$. The Johnson eigenvalues $p_j=1-j(2m+1-j)/m^2$ give $I(f)\ge1$, with equality only on level one, and force $\|f-\Pi_1 f\|_2=o(1)$ by the odd-level gap. For bounded $m$ this is impossible. A sign-valued level-one function $L=\sum_i a_i\chi_i$ has $a_i-a_j\in\{0,1,-1\}$ by considering an exchange. Thus up to a constant the coefficients have two values differing by one. The number of selected indices of the upper value among a middle set must take only two values, so exactly one coefficient is exceptional. Such a function is a point or its negative.

For $m\to\infty$, the fourth moment argument in [the high-level proof](Harmonic-Signings.md#a-lower-payment-would-have-to-be-near-a-point) gives $f=\pm\chi_i$ outside a complementary-invariant set $A$ of density $\alpha=o(1)$. To recall the argument, write $L=\Pi_1 f=\sum a_i\chi_i$ with $\sum a_i=0$. Then $\sum a_i^2\to1$. Its sixth moment is bounded by first taking a random matching and then independent transversal signs. Thus $\mathbb E L^4\to1$, while expanding gives $3(\sum a_i^2)^2-2\sum a_i^4+o(1)$ by the second and fourth distinct-sign moments. Hence $\max|a_i|\to1$.

The unweighted outgoing boundary of $A$ is at least $(1-p_2)\alpha(1-\alpha)=(4-o(1))\alpha/m$, by the even-level gap. Its weighted boundary satisfies the same lower bound. Flipping a point on $A$ could lower cost only if this boundary were less than twice its share on exchanges of $i$, at most $(2+o(1))\alpha/m$. This is impossible, proving stability.

Take
$$
             w=1-c(\delta_h-\mathbb E[\delta_h\mid e]).
$$
Its mean conditional on each exchanged pair is one, so it satisfies the point equations. Its target cost after normalization is $I(h)-cV(h)$.

## Almost deterministic pairs

Put $q_{ij}=\mathbb E[\delta_h\mid e=\{i,j\}]$, let $b_{ij}$ be its nearest bit and $d_{ij}=|q_{ij}-b_{ij}|$. We first record that there is a subset $A\subseteq [2m]$, $|A|\le m$, such that for the parity $p_A(X)=(-1)^{|X\cap A|}$,
$$
                I(hp_A)\le 14 V(h).                                  \tag{1}
$$
Indeed $d_{ij}\le 2q_{ij}(1-q_{ij})$. For a triangle $i,j,l$ take a uniform $(m-1)$-set $K$ off these three points. The three actual differences of $h(K+i),h(K+j),h(K+l)$ have even sum. Their mismatch probabilities relative to $b$ are at most twice the respective $d$'s, since avoiding the third point has conditional probability $1/2$ in a uniform exchange. Thus the number of odd $b$-triangles is at most $2(2m-2)\sum_{i<j}d_{ij}$. Choose a point $p$ in at most $6\sum d_{ij}$ of them, by averaging. Put $A=\{i\ne p:b_{pi}=1\}$. Its cut agrees with $b$ except on pairs forming an odd triangle with $p$. Replacing $A$ by its complement if needed does not change the cut. The total summed error is at most $7\sum d_{ij}$, proving (1) since the exchanged pair is uniform.

Now suppose $I(h)$ remains bounded and $V(h)\to0$. By (1) we have
$$
     |I(h)-I(p_A)|=o(1),\qquad
          I(p_A)=\frac{|A|(2m-|A|)}{2m-1}.
$$
Thus $|A|$ is bounded. The product $g=hp_A$ has $I(g)=o(1)$, so is constant up to $o(1)$ vertex probability by the ordinary spectral gap $1-p_1=2/m$. In particular $|A|$ must be odd, since otherwise $g$ is antipodal.

Pair off all but one point of $A$ in a fixed way. Match the remaining points uniformly, take a uniform transversal and exchange the matched pairs in random order. This is a shortest path to a complement, on which $p_A$ changes exactly once. The expected number of changes of $g$ is $o(1)$.

To see this, at every time the current transversal is uniform conditional on splitting the prescribed pairs. This event has probability bounded below by a positive constant depending only on the bound on $|A|$. Thus every one of the bounded number of prescribed swaps has probability $o(1)$ of a $g$-change, by the vertex estimate applied at both endpoints. A uniform swap among the remaining pairs gives a uniform directed Johnson edge conditional on splitting the prescribed pairs and avoiding all their points in the exchange. Indeed on the remaining ground the random transversal is uniform, and its matching conditional on that transversal is a uniform bijection to the opposite side. The conditioning again has probability bounded below, so these swaps in total have expected cost $O(I(g))=o(1)$. Consequently $\tau(h)\le1+o(1)$.

## A strict neighborhood of three

If the strict conclusion failed for every $\epsilon>0$, there would be examples with $\tau(h)\ge3$ and $I(h)\to3$. The first inequality forces $V(h)\to0$, contradicting the preceding result for unbounded $m$. For bounded $m$ a fixed example would have $I=3$ and $V=0$. Then (1) gives an exact parity up to reversal. Its support size is odd, and the same matching construction has exactly one change. This also contradicts $\tau(h)\ge3$.
