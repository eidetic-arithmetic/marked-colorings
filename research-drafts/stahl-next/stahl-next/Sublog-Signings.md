# A growing window of Johnson levels

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Interior-level proof](Interior-Levels.md) · [Fourth moments](Harmonic-Signings.md#fourth-moments-on-the-slice)

We extend the interior-level result. Use its notation $P,p_j,V_j,\delta_f,I(f),P_i$ and its numbering. A reference sign function $h_0$ need not be antipodal.

**Theorem.** Suppose $m\to\infty$, $r\ge\alpha m$ for fixed $\alpha>0$, and $h_0\in V_{\ge r}$ with
$$
        D_0=1+m(p_r-\langle h_0,Ph_0\rangle)=o(\log m).
$$
Take any sign $q$ with $I(q)=o(\log m)$ for which $h=h_0q$ is antipodal. Then $\tau(h)\to1$. This includes all antipodal signings in a band of width $o(\log m)$ at linear degree, and in particular all signings supported in degrees $m-o(\sqrt{m\log m})$ through $m$. One can also change such a signing on an arbitrary fraction $o((\log m)/m)$ of the vertices, retaining antipodality.

Put $D=D_0+I(q)=o(\log m)$. Constants below may depend on $\alpha$ and a fixed bound for the normalized payment under consideration. We use
$$
   \mathcal E(v)=\langle v,(I-P)v\rangle
                =\tfrac12\mathbb E(v(X)-v(Y))^2 .
$$
In particular $\mathcal E(q)=2I(q)/m$.

## Conditional agreement weights

The [weight construction (2) and (3)](Interior-Levels.md#matching-finitely-many-coordinates-on-the-agreements) applies directly to $h$ with $B_{\alpha/2}$ in place of $B_\alpha$. Here is the verification of (5) for $h$. For the fixed-degree test $F$ and $M=\mathbb E|F|$ use the same estimates (6), with $a=\sqrt{F_+}$ and $b=P_i a$. Both $a,b$ have $L^4$ norm $O_d(\sqrt M)$, by Jensen for $b$. Thus
$$
       \mathcal E(qa)+\mathcal E(qb)=o(M).
$$
Indeed $\mathcal E(a)+\mathcal E(b)=O_d(M/\sqrt m)$, and the additional term from changes of $q$ is $O_d(M\sqrt{D/m})$ by Cauchy-Schwarz. It follows that $qa,qb$ are within $o(\sqrt M)$ of levels up through $r/2$. Multiplying these low parts by $h_0$ puts them in levels at least $r/2$. Consequently the estimate for $\langle ha,P_i(hb)\rangle$ in (5) holds with $1-\alpha/2$ in place of $1-\alpha$.

For the linear terms, $h=h_0q$ is within $o(1)$ in $L^2$ of levels at least $r/2$ by the same projection argument applied to $q$. Since $F_+$ has negligible mass there, both linear terms are $o(M)$. This proves (5) with the indicated replacement and supplies the weights. It also proves asymptotic balance of $h$ conditional on any bounded number of points, uniformly in their choice.

## Signs of moderately small influence

Suppose $f$ is even or odd and satisfies $m\mathbb E z\delta_f=O(1)$ for these weights. Then
$$
     m\Pr(\delta_f=1,\ \delta_{h_0}=0)=O(D)
$$
since $\delta_h$ differs from $\delta_{h_0}$ only when $q$ changes. Apply the proof of (10) and (11) using $h_0$, so all the errors there are $O(D/m)$. With $a=\Pi_{\le r/3} f$ and $b=\Pi_{\le r/3}(h_0 f)$ we obtain
$$
  \|f-a-h_0b\|_2^2=O(D/m),\qquad
  I(f)/I(h_0)=\|b\|_2^2+O(D/m),\qquad
  \mathcal E(a)+\mathcal E(b)=O(D/m).                            \tag{15}
$$

A sharper form of the rounding step is useful. For $s=\pm1$ put $U=a+s b$ and $R=||U|-1|$. Then $\mathcal E(R)=O(D/m)$ and $\mathbb E\mathbf1_{h_0=s}R^2=O(D/m)$. Thus $R_0=\Pi_{\le r/3}R$ differs from $R$ by squared norm $O(D/m)$, and
$$
        \mathbb E R_0^2=2\mathbb E\mathbf1_{h_0=s}R_0^2=O(D/m)
$$
by the degree restriction. Consequently the sign $G_s=\operatorname{sign}(a+s b)$ has squared distance $O(D/m)$ from $a+s b$, and $I(G_s)=O(D)$ since the norm of $I-P$ is at most two.

Read these signs relative to the target by putting
$$
                F_s(X)=G_{s q(X)}(X).
$$
Then $I(F_s)=O(D)$, since a change requires a change of $q$ or one of the two $G$'s. Moreover
$$
     \Pr(f\ne F_h)=O(D/m),\qquad
     I(f)/I(h)=\Pr(F_+\ne F_-)+o(1).                               \tag{16}
$$
For the first assertion use (15) and the rounded signs. For the second observe that $|I(h)-I(h_0)|\le I(q)$ and $I(h_0)$ has order $m$. Also $\Pr(F_+\ne F_-)=\Pr(G_+\ne G_-)$, with $(G_+-G_-)/2$ close to $b$ in $L^2$.

## Where the influence can lie

For either $F=F_s$ put
$$
       p_i(F)=\Pr_{P_i}(F(X)\ne F(Y)),
$$
using a uniform initial vertex. We claim
$$
    p_i(F)\le C_\alpha\Pr_{P_i}(\delta_f=1,\ \delta_h=0)
                   +O_\alpha(D/m)                                \tag{17}
$$
uniformly in $i$.

Let $u(X)=\Pr_{P_i}(\delta_F=1\mid X)=(1-F(X)P_iF(X))/2$. We have
$$
   \mathbb E u=p_i(F),\quad
   \mathcal E(u)=O(D/m),\quad
   \mathbb E u(1-u)=\tfrac14(1-\|P_iF\|_2^2)=O(D/m).
$$
The energy bound follows from level preservation of $P_i$ and boundedness of both factors. For the last bound, $P_i^2$ uses only loops and ordinary exchanges avoiding $i$, with transition probabilities on the latter bounded by twice the ordinary uniform ones. Thus on a $P_i$ edge
$$
      \mathbb E|\delta_F-u(X)|=2\mathbb E u(1-u)=O(D/m).
$$
By symmetry the same applies at $Y$.

Write $p=p_i(F)$ and $V=qu$. Then $\mathcal E(V)=O(D/m)$ by the product bound and $|u|\le1$. As $h u=h_0 V$, its squared norm in levels below $r/2$ is $O(D/m)$ by projecting $V$ through $r/2$ first. Applying (4) on higher levels, with no cross terms, yields
$$
    \mathbb E_{P_i} u(X)u(Y)h(X)h(Y)
       \ge -(1-\alpha/2)p-O(D/m).
$$
Replacing $u(X)u(Y)$ by $u(X)$ costs $O(D/m)$ since each of them differs from $\delta_F$ by this much in mean absolute value.

The linear terms $\mathbb E h u$ and $\mathbb E (P_i h)u$ are $O(\sqrt{p D/m}+D/m)$. For $\mathbb E h u$, write it as $\mathbb E h_0(q u^2)+O(D/m)$. The product $(qu)u$ differs in $L^1$ by $O(\sqrt{pD/m})$ from the product of its two projections through $r/3$, because both factors have squared norm at most $p$ and energy $O(D/m)$. That product is orthogonal to $h_0$. For $\mathbb E (P_i h)u$, moving $P_i$ to $u$ works with the same argument. Indeed $\mathbb E|P_i u-u|=O(D/m)$ by the preceding $P_i$ edge estimates.

Expanding the two agreement indicators as in (5) now gives
$$
  \Pr_{P_i}(\delta_F=1,\ h(X)=h(Y)=s)
       \ge (\alpha/8)p-O(\sqrt{pD/m}+D/m)
       \ge (\alpha/16)p-O_\alpha(D/m).
$$
Replacing $F$ by $f$ on color $s$ costs $O(D/m)$ by (16) and uniformity of the endpoints. This proves (17).

## A bounded energy approximation

Let $A$ consist of the $\lfloor\sqrt m\rfloor$ largest $p_i(F)$, with ties settled arbitrarily. By (17)
$$
       \sum_{i\in A}p_i(F)=O(1),
$$
since summing the probabilities for the right side over all $i$ gives $2m\Pr(\delta_f=1,\delta_h=0)=O(1)$. Thus $p_i(F)=O(m^{-1/2})$ off $A$.

We show that $W=\mathbb E[F\mid X\cap A]$ satisfies
$$
             \|W-F\|_2=o(1),\qquad m\mathcal E(W)=O(1).          \tag{18}
$$
The second conclusion follows by averaging over permutations of points outside $A$. Only swaps touching $A$ can affect $W$. By convexity their total energy is at most the corresponding sum for $F$, and $\sum_{j\ne i}\|F-T_{ij}F\|_2^2=4m p_i(F)$.

For the first conclusion put $J=\lfloor(\log m)/100\rfloor$.
The [quantitative fourth moment bound](Signing-Variation.md#separation-from-every-point)
gives for degrees at most $J$
$$
     \|v\|_4^2\le (2J+1)^{1/4}7^J \|v\|_2^2 .
$$

For $i,j$ outside $A$, writing $(ij)$ as $(ik)(jk)(ik)$ and averaging in $k$ as in the compactness argument gives $\Pr(F\ne T_{ij}F)=O(m^{-1/2})$. Therefore
$$
 \|(I-T_{ij})\Pi_{\le J}F\|_2^2\le
      O((2J+1)^{1/4}7^J m^{-1/4})\|(I-T_{ij})F\|_2^2.
$$
On the fibers fixing $A$ the unnormalized gap is $n-|A|$. Summing this estimate and dividing by twice that gap bounds the conditional variance of the low projection by $O((2J+1)^{1/4}7^J m^{-1/4}D)=o(1)$. The higher degrees have squared norm $O(D/J)=o(1)$. Thus (18) holds.

Finally apply the [compactness argument](Interior-Levels.md#compactness-on-finitely-many-points) to $W$, which has bounded normalized energy and is close to the sign $F$. Apply this to both $F_+,F_-$ with a common ordering by the sum of their scores. Their limiting labels have the complement relation from the parity of $f$ since $h$ is asymptotically unbiased on every fixed list of points and (16) gives convergence in probability to the indicated labels. Equation (16) gives exactly (12) on the limit cube. All arguments from [the limiting price](Interior-Levels.md#the-limiting-price) onward now apply unchanged, proving the theorem.
