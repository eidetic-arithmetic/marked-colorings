# Antipodal near-collisions from small circulations

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Application to the marked price](Beyond-Square-Root.md#the-price-consequence) · [The one-corner estimate](Owner-Winding.md#moving-a-square-charge-to-one-corner)

## A cube theorem without antipodality of the labels

On the uniform sign cube of dimension $n\to\infty$ let $f_c$ be $M\le B\sqrt n$ signs, $B$ fixed. Write $x^i$ for a flip, $D_i v(x)=(v(x)-v(x^i))/2$, $D v=(D_i v)_i$, $\mathcal L=\sum_i D_i$ and $Q_r$ for the noise operator (multiplier $r^{|S|}$ on Walsh monomial $S$). Give arrays indexed by directions their Euclidean norms. Write
$$
        \langle b_c\rangle=\frac1{\sqrt n}\sum_c b_c,\qquad
        \langle b_{cd}\rangle_2=\frac1n\sum_{c,d} b_{cd}.
$$
These brackets are normalized sums, of masses at most $B$ and $B^2$. For each ordered pair use
$$
 w_i^{cd}=\tfrac12(f_c(x)+f_c(x^i))D_i f_d(x),\qquad
 A_{ij}^{cd}=D_i w_j^{cd}-D_j w_i^{cd}.
$$
On every two-dimensional face pick one corner, separately for each pair of labels but using the same corner for both orders of the axes. Let $H_{ij}^{cd}$ equal $A_{ij}^{cd}$ there and zero at the other corners. The diagonal $i=j$ is always zero.

Assume
$$
\begin{aligned}
 &\left\langle \max_i \mathbb E |D_i f_c|^2\right\rangle=o(1),\\
 &V=\langle |Df_c|\rangle\le V_0+V_1,\quad
       V_0,V_1\ge0,\qquad \|V_0\|_4\le K,\quad \|V_1\|_1=o(1),\\
 &\left\langle\mathbb E|H^{cd}|\right\rangle_2=o(1),\qquad
   \left\langle\mathbb E\left(\sum_i|D_i f_c D_i f_d|^2\right)^{1/2}
                                                        \right\rangle_2=o(1).
\end{aligned}                                                       \tag{1}
$$

**Theorem.** For every $\epsilon>0$ there is $\gamma(\epsilon,K)>0$, **independent of $B$**, such that
$$
      \liminf_{n\to\infty}\Pr\big[\langle |f_c(x)-f_c(-x)|\rangle
                                  <\epsilon\big]\ge\gamma(\epsilon,K).
                                                                    \tag{2}
$$
No individual label is required to have opposite values at opposite corners.

We prove this by restricting polynomials to a random two-sphere. In the limit, every finite set of linear readings with bounded coefficients has differential of rank at most one. The sphere then forces a collision. The gradient moment makes a whole neighborhood count and allows a fixed finite choice of readings.

## An approximate potential on the cube

For $0<r<1$ put $a_c=Q_r f_c$. In limits below first let $n$ tend to infinity with $r$ fixed, then let $r\uparrow1$. We show that there are real functions $P^{cd}$ with
$$
 \lim_{r\uparrow1}\limsup_n
         \left\langle\mathbb E|a_c D a_d-DP^{cd}|\right\rangle_2=0 .
                                                                    \tag{3}
$$
The functions may depend on $r$.

Here are three estimates from [the noise calculation](Cube-Winding.md#a-cube-estimate-for-forms), using $\mathcal L^{-1}$ zero on constants:
$$
\begin{aligned}
 |DQ_r v|&\le C_r\|v\|_\infty,\qquad C_r=r/\sqrt{1-r^2},\\
 \mathbb E\left|\sum_i D_i\mathcal L^{-1}b_i\right|
                &\le(\pi/2)\mathbb E\left(\sum_i |b_i|^2\right)^{1/2},\\
 \mathbb E|v-Q_r v|&\le(\arccos r)\mathbb E|D v|.
\end{aligned}                                                       \tag{4}
$$
The second holds also for Euclidean vector-valued $b_i$. For the last, test against $g$ bounded by one. Integrate $\mathbb E\sum_i D_i v D_i Q_t g$ in $dt/t$ from $r$ to one, using the first bound. At $r=0$ this gives the mean deviation estimate.

Suppress $c,d$ and set $P=\mathcal L^{-1}\sum_i D_i w_i$. Since $w_i$ is odd in its axis, the [one-corner identity](Owner-Winding.md#moving-a-square-charge-to-one-corner) gives
$$
 w_j-D_j P=4 D_j v_j,\qquad v_j=\sum_i D_i\mathcal L^{-1}H_{ij}.
$$
The vector $v$ has first norm at most $(\pi/2)\mathbb E|H|$. For fixed $r$,
$$
   \mathbb E\left(\sum_j|Q_r D_j v_j|^2\right)^{1/2}
        \le \frac1{1-r}\mathbb E|v| .
$$
Indeed the absolute value of each entry is bounded by $(1-r)^{-1}Q_r|v_j|$, by comparing the two noise kernels at a flip. Now use Jensen. Thus $P^{cd}=Q_rP$ gives a gradient approximating $Q_r w$ in averaged first norm up to $o(1)$ at fixed $r$.

Replacing $w_i$ by $f_c D_i f_d$ costs $o(1)$ by the last assumption in (1) and Jensen. Couple $x,y$ by noise $r$. Since $Q_r$ commutes with $D_i$, replacing $Q_r(f_c D f_d)$ by $a_c D a_d$ costs at most
$$
                  \mathbb E\, V(y)\left\langle|f_c(y)-a_c(x)|\right\rangle .
$$
The bracket is at most $2B$ and its mean tends to zero in the indicated limits. Indeed for signs $\mathbb E|f_c(y)-f_c(x)|=\mathbb E|Q_r f_c(x)-f_c(x)|$, so use (4) twice. The $V_1$ term costs $o(1)$ at fixed $r$, and the $V_0$ term tends to zero by Cauchy–Schwarz. This proves (3).

## Replacing bits by normal variables

For any function $v$ on the cube use its multilinear Walsh extension $\widetilde v$ on $\mathbb R^n$, and ordinary gradient $\nabla$. On the cube $\partial_i\widetilde v=x_i D_i v$. For $G$ a standard Gaussian vector and also for sign inputs, orthogonality gives
$$
   \mathbb E|\widetilde v|^2=\sum_S\widehat v(S)^2,\qquad
   \mathbb E|\nabla\widetilde v|^2=\sum_S |S|\widehat v(S)^2.
                                                                    \tag{5}
$$

We give the replacement details, including how to transfer (3) when its potentials have no stipulated influence bounds.

**Bounded degree.** Consider a fixed finite list of multilinear polynomials of bounded degrees and bounded second norms. Suppose the maximum over coordinates of the sum of squared coefficients touching that coordinate tends to zero. Their values and entire gradient vectors have asymptotically the same expectations under signs and independent standard normals for bounded smooth tests with uniformly bounded first three derivatives in Euclidean operator norm. This includes gradients of growing dimension.

To see this regard the list of values and gradients as one vector-valued multilinear polynomial $F$. The sum of squared vector coefficients touching $i$ is at most $(1+\deg F_{\rm orig})$ times the corresponding original sum, using the largest original degree. The sum of these quantities over $i$ is bounded. Replace inputs one at a time. In $F=U+x_i V_i$ the terms through second order in Taylor's formula cancel in expectation. The error is at most a fixed constant times $\mathbb E|V_i|^3$, bounded by a degree constant times $(\mathbb E|V_i|^2)^{3/2}$. Indeed a scalar multilinear polynomial $p$ on any mixture of the two input laws has
$$
            \|p\|_4^2\le\sum_S 3^{|S|}\widehat p(S)^2.
$$
Induct using $\|u+x_i v\|_4^2\le\|u\|_4^2+3\|v\|_4^2$ for $u,v$ independent of $x_i$, by expanding and using the fourth moment at most three. Sum over components by the triangle inequality in $L^2$ for the squared norm. The total replacement error tends to zero.

In particular we may test norms, clipped norms and products of a fixed number of clipped values or norms. We may compare the means of
$$
                       |\widetilde u\nabla\widetilde v-\nabla\widetilde p|
                                                                    \tag{6}
$$
as well. For precision, first cut off outside a large ball in the joint Euclidean norm, using a smooth function of its square. The fourth-moment estimates make the discarded mean small uniformly for bounded degree. On the ball replace a norm $|z|$ by $(|z|^2+\delta^2)^{1/2}$ and use smooth scalar approximations to any clipping functions. These tests have the required dimension-independent derivative bounds for fixed ball and $\delta$. Bounded Lipschitz tests of finitely many real coordinates follow by ordinary smooth approximation.

**Smoothed inputs.** At fixed $r<1$ the replacement conclusions just stated also hold for $Q_r f$ for signs with maximum influence tending to zero. Use truncation at degree $l$ and then let $l\to\infty$. For values and gradients together the squared tail norm is at most
$\sup_{k>l}(1+k)r^{2k}$ by (5). This controls errors also in (6), by Cauchy–Schwarz for the product. The same reasoning works for bounded functions smoothed at any other fixed noise parameter, and for reflection $G\mapsto-G$. In particular squared gradient norms at fixed $r$ are uniformly integrable, by the bounded-degree fourth-moment estimate and the uniform second-norm approximation. All of these comparisons are uniform along sequences with vanishing maximum influence.

## Transferring the potentials

Write $F_c=\widetilde{a_c}$. We claim there are polynomials $P_G^{cd}$ with
$$
        \lim_{r\uparrow1}\limsup_n
        \left\langle \mathbb E_G
            |F_c\nabla F_d-\nabla P_G^{cd}|\right\rangle_2=0 .
                                                                    \tag{7}
$$
It suffices at each fixed $r$ to transfer the individual error in (3) up to any fixed extra tolerance. Discard from this comparison the labels with maximum influence above a threshold tending sufficiently slowly to zero, using the first condition of (1). Their number is $o(\sqrt n)$, so pairs meeting them cost $o(1)$ with potential zero by (5) and Cauchy–Schwarz. For any remaining pair write $b=a_c$, $a=a_d$, $p=P^{cd}$, $e=\mathbb E|bDa-Dp|$.

Normalize $p$ to have mean zero. We can take $e\le C_r$, by using zero if that is better. Then $\mathbb E|p|\le\pi C_r$ by (4). Clip $p$ to $[-L,L]$ for a large fixed $L>4C_r$. At a point with $|p(x)|\le L/2$, a changed gradient entry has retained its sign and magnitude at least $L/4$, so its error against $bDa$ cannot increase. Elsewhere the clipped gradient is obtained by a diagonal contraction with entries between zero and one, so the error norm increases by at most $C_r$. The mean cost of this clipping is at most $2\pi C_r^2/L$.

Next smooth the clipped potential by $Q_\sigma$ for fixed $\sigma<1$ sufficiently close to one. Its gradient now approximates $Q_\sigma(bDa)$ by contraction in vector first norm. This target is uniformly close to $bDa$ in that norm as $\sigma\uparrow1$. Indeed between two $\sigma$-correlated corners the vector difference is bounded by $C_r$ times the change in $b$ plus the norm of the change in $Da$. The mean squares of the latter two changes are bounded in sum by
$$
                 2\sup_{k\ge0}(1+k)(1-\sigma^k)r^{2k}
$$
using Walsh coefficients and (5).

Finally, average this smoothed potential over the coordinates in $J$ on which its squared coefficient mass is above $\eta$. There are at most $L^2\sup_k k\sigma^{2k}/\eta$ such coordinates. This averaging is conditional expectation, commutes with $D$ and costs at most the mean variation of $bDa$ under resampling these coordinates. At fixed $r$ the latter is bounded by a constant depending on $r$ times
$$
          \sqrt{|J|\,\max_i\big(\mathbb E |D_i f_c|^2+
                                        \mathbb E |D_i f_d|^2\big)} .
$$
Indeed use the preceding product estimate and sum squared Walsh coefficients meeting $J$, charging each to one such coordinate, with $(1+k)r^{2k}$ bounded. Take $\eta\downarrow0$ sufficiently slowly. The resulting potential is still $Q_\sigma$ of a function bounded by $L$, has maximum squared coefficient mass tending to zero, and has cost at most $e$ plus the chosen tolerance. The smoothed replacement argument only uses the vanishing coordinate masses of the **smoothed** polynomials, since truncation decreases these masses.

On signs the norm in (6) for this potential agrees exactly with the cube gradient error, by the factors $x_i$. Apply replacement to its multilinear extension. Taking the tolerance arbitrarily small proves (7), for example by using near-minimizers of the Gaussian costs.

## Random two-spheres

Take three independent standard Gaussian vectors and use them as the columns of a linear map $G:\mathbb R^3\to\mathbb R^n$. On the unit sphere $\mathbb S^2$ with normalized area write
$$
                       U_c(z)=F_c(Gz),\qquad L_{cd}(z)=P_G^{cd}(Gz),
$$
where $P_G^{cd}$ denotes the fixed polynomial from (7), chosen before sampling the map. For a unit tangent $t$ at $z$, $Gt$ is standard Gaussian independent of $Gz$. Consequently the expected norm of a pulled-back one-form at $z$ is an absolute constant times the Gaussian mean norm of the original one-form. Equation (7) gives
$$
            \mathbb E_G\int\langle |U_c\,dU_d-dL_{cd}|\rangle_2=o(1)
                                                                    \tag{8}
$$
in the iterated limits. We record three additional facts.

1. $\mathbb E_G\int\langle\operatorname{dist}(U_c,\{-1,1\})\rangle=o(1)$ in the same limits. On signs this follows from (4). For fixed $r$ transfer by replacement and the second norms, treating the $o(\sqrt n)$ exceptional labels by (5).
2. For any bounded Lipschitz $\psi$ on the real line,
$$
 \mathbb E_G\int\psi(\langle|U_c(z)-U_c(-z)|\rangle)
        =\mathbb E_x\psi(\langle|f_c(x)-f_c(-x)|\rangle)+o(1).       \tag{9}
$$
Indeed clip the $U_c$ at one in absolute value, with negligible cost by item 1. The aggregate lies in $[0,2B]$. Approximate $\psi$ uniformly on that interval by a polynomial. For each power expand the normalized sums and apply replacement to a fixed number of labels and their reflections, including repetitions. Terms involving exceptional labels have total mass $o(1)$ for each fixed power. This gives the corresponding clipped expression at sign inputs. There $a_c$ is already bounded by one, and we may remove noise by (4).
3. The speed $S(z)=\langle |dU_c(z)|\rangle$ satisfies
$$
       S\le S_0+S_1,\qquad
       \limsup_{r\uparrow1}\limsup_n\mathbb E_G\int S_0^4
             \le C K^4,\qquad \mathbb E_G\int S_1^2=o(1),          \tag{10}
$$
with an absolute constant $C$ and nonnegative terms. To see this, truncate each Euclidean gradient $\nabla F_c$ radially at $C_r$ before pulling back, assigning its excess to the second term. For fixed $r$,
$$
   \mathbb E_G\left\langle\min(|\nabla F_c(Gz)|,C_r)\right\rangle^4
        \le K^4+o(1).
$$
Indeed expand the fourth power and transfer as in item 2. On the cube, $\langle |D a_c|\rangle\le Q_r V_0+Q_r V_1$, and it is bounded by $BC_r$. The first majorant has fourth norm at most $K$. The contribution above it has first norm $o(1)$ and is bounded by $BC_r$, so its fourth norm tends to zero for fixed $B,r$. For the excess of the individual gradient over $C_r$, replacement and uniform integrability of squared gradient norms give vanishing second moment on nonexceptional labels, since there is no such excess on signs. The other labels again use (5). By the triangle inequality in second norm, the sum of the excess lengths divided by $\sqrt n$ also tends to zero in second norm. Conditional on $Gz$, pulling back the vectors to the tangent plane multiplies each of their second or fourth norms by just an absolute factor times its length. The triangle inequality for these conditional norms proves (10).

## Rank one and a neighborhood of a collision

We finish with a deterministic observation about the sphere. Suppose smooth families $U_c$ along a sequence satisfy the conclusions (8), item 1 and (10) with expectations removed, $\|S_0\|_4$ bounded by $K'$ and $\|S_1\|_2\to0$. Define
$$
                    d_n(z,w)=\langle|U_c(z)-U_c(w)|\rangle .
$$
For any fixed $\epsilon>0$ the area proportion with $d_n(z,-z)<\epsilon/2$ has positive lower limit bounded below in terms of $\epsilon,K'$ only.

First there are sets $E_n$ of area $1-o(1)$ on which, uniformly,
$$
 \begin{aligned}
  d_n(z,w)&\le C K'\operatorname{dist}(z,w)^{1/2}+o(1)
                       &&(z,w\in E_n),\\
  \langle\operatorname{dist}(U_c(z),\{-1,1\})\rangle&=o(1)
                       &&(z\in E_n).
 \end{aligned}                                                       \tag{11}
$$
For the first estimate compare each endpoint to a common random intermediate point in a ball of radius comparable to their separation. Integration along radial segments in a spherical chart bounds the mean distance to this point from $z$ by
$$
    C\int_{\operatorname{dist}(z,y)\le C\operatorname{dist}(z,w)}
                S(y)\operatorname{dist}(z,y)^{-1}\,dy ,
$$
and likewise for $w$. For small separations take the ball of radius their separation about the midpoint. In polar coordinates about either endpoint its normalized area density is bounded by $Ct/\operatorname{dist}(z,w)^2$ at radius $t$, giving the displayed bound by integrating the speed up to $t$. For separations bounded away from zero take the whole sphere, using that the integral of $\sin t$ from $u$ to $\pi$ divided by $\sin u$ is $\cot(u/2)\le 2/u$. Hölder's inequality gives the required square-root modulus for $S_0$. The integral with $S_1$ over the entire sphere has first norm tending to zero as a function of $z$, by integrability of the kernel. Discard a set of vanishing measure using this and item 1. This proves (11).

Fix a small radius $\delta>0$ depending only on $\epsilon,K'$ with $CK'(3\delta)^{1/2}<\epsilon/32$. Use finitely many anchors $z_j\in E_n$ forming a $2\delta$-net with uniformly bounded cardinality, by moving a fixed $\delta$-net by at most $\delta$. Take signs $\theta_{jc}$ closest to $U_c(z_j)$, and readings
$$
                 g_j(z)=\langle\theta_{jc} U_c(z)\rangle
                          -\int\langle\theta_{jc} U_c\rangle .
$$
For $z,w\in E_n$ with $z$ within $2\delta$ of $z_j$,
$$
                    d_n(z,w)\le |g_j(z)-g_j(w)|+\epsilon/8+o(1). \tag{12}
$$
Indeed the triangle inequality through the sign vector at the anchor costs at most twice the distance from $U(z)$ to that vector, plus the scalar difference and at most twice the distance of $U(w)$ to its nearest signs. This follows from $|\theta-v|=1-\theta v$ for signs $\theta,v$. Apply (11).

Along a subsequence the finitely many readings converge strongly in $L^2$ and weakly in $W^{1,2}$ by Poincaré and Rellich compactness. Their limits are in $W^{1,4}$. Indeed each gradient has length at most $S_0+S_1$, so split it into a part bounded in fourth norm and an error vanishing in second norm. Use the continuous representatives of the limits. On $E_n$ convergence to the limits is uniform, by (11) and convergence in measure. Any fixed discrepancy would persist on a fixed-radius ball intersected with $E_n$.

Write $g,h$ for any two readings, now indexing their sequences by $n$. By (8), the one-form $g_n\,dh_n$ differs from an exact form by $o(1)$ in first norm. Indeed take the normalized sum with the two sets of sign coefficients in (8), absorbing the subtracted constant times $dh_n$ into the exact form. By strong times weak convergence this gives $d(g\,dh)=0$ distributionally for the limiting functions. Hence $dg\wedge dh=0$ almost everywhere by the Sobolev product rule, also obtained by smooth approximation. This holds for every pair.

**Why a collision follows.** Every two-coordinate projection of the limiting map has planar area zero. Here are details. A continuous $W^{1,4}$ map from a surface to the plane takes area-null sets to area-null sets. In a chart cover a null set by an open set of arbitrarily small area and decompose the open set into squares with disjoint interiors and closures inside it, for instance maximal dyadic squares with a fixed enlargement contained in it. By Morrey's inequality on each square $Q$ the squared image diameter is bounded by
$$
             C |Q|^{1/2}\left(\int_Q |\nabla(g,h)|^4\right)^{1/2}.
$$
Summing by Cauchy–Schwarz proves the assertion. Up to a null set the map is covered by countably many Lipschitz restrictions. Indeed on a smaller chart restrict the local Hardy–Littlewood maximal function of $|\nabla(g,h)|^4$ to values at most an integer $j$. Morrey on a ball of radius comparable to the distance between two such points gives a Lipschitz bound $Cj^{1/4}$ at small distances. On these pieces the Lipschitz area formula gives zero area because the Jacobian vanishes almost everywhere. For instance extend the components Lipschitzly to the chart and use equality of Sobolev gradients almost everywhere on the agreement set. This proves the projection claim.

Use a sufficiently fine rectangular grid in the space of readings. Choose its shifts so that no two coordinates are simultaneously on grid boundaries anywhere in the image. This is possible by the planar null sets just proved, taking a finite union over pairs and a countable union over translates. By compactness sufficiently small closed strips around the boundaries still have no double occurrence. Round each coordinate to its interval center, interpolating linearly in the strips. This approximates the map continuously to within the mesh in every coordinate and takes values in a finite graph. A map from the simply connected sphere lifts to its universal tree. Its compact image lies in a finite subtree, which embeds in the plane. Borsuk–Ulam gives a point with identical values at antipodes for the rounded map. Taking the mesh to zero and using compactness gives such a point $z_*$ for the limiting readings.

Their common modulus in (11) holds on the entire sphere in the limit. Thus on the ball of radius $\delta$ about $z_*$ each limiting reading differs at antipodes by less than $\epsilon/16$. By (12) and uniform convergence on $E_n$, the distance $d_n(z,-z)$ is less than $\epsilon/2$ on this ball after excluding $z$ or $-z$ outside $E_n$. The ball has positive normalized area depending only on $\epsilon,K'$. The subsequence argument may be made starting along a subsequence attaining the lower limit. This proves the deterministic observation.

## Returning to the cube

In (9) take $0\le\psi\le1$ equal to one through $\epsilon/2$ and zero from $\epsilon$ onwards, linear between. Along any subsequence attaining the lower limit of its cube means, choose $r\uparrow1$ sufficiently slowly to retain all the iterated estimates. By (10) there is a fixed $K'$ depending only on $K$ such that $\|S_0\|_4\le K'$ with probability at least $3/4$ for all large $n$. The other errors in (8), item 1 and (10) tend to zero outside sets of probability $o(1)$. On the resulting event the lower limit of the infimum of the spherical $\psi$-means is at least the positive ball area just obtained, by the deterministic observation applied to any sequence of choices. Hence the lower limit of the expectations is at least half that area. Now (9) proves (2).

The order of limits matters. The transfer errors can depend on $B$ and the smoothing parameter. The final modulus and the ball area depend on neither.
