# Paying for winding at a single corner

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

Let $m\ge2$ and suppose $N=2ms+\Delta$ binary labels on the $m$-sets of $2m$ points are opposite at complements. Suppose $s$ is a nonnegative integer and on every exchange their Hamming distance satisfies
$$
                   D(X,Y)\le 2s+{\bf1}_{h(X)\ne h(Y)}
$$
for a binary coloring $h$. Choose any list of labels to remove, assigning each removed label a signed point indicator as approximation. Denote by $s_i$ the number assigned to point $i$, by $M$ the number of remaining labels, and set
$$
 A=\sum_i (s-s_i)_+,\qquad
 Q=\sum_{\text{removed }c}\Pr[f_c(X)\ne g_c(X)]
$$
where $X$ is uniform, $f_c$ is the label and $g_c$ its assigned indicator. No optimality of the assignments is needed. Then
$$
             \boxed{\binom M2\le
                 2\sqrt2\,\pi^3\,(1+M+\sqrt m)(A+2Q).}           \tag{1}
$$
In particular
$$
             M=O(1+A+Q+m^{1/4}\sqrt{A+Q}).
$$
A nonzero excess on the scale $\sqrt m$ is impossible if one can cover $s$ slots per point up to total deficit $o(\sqrt m)$ by labels of total error $o(\sqrt m)$. Indeed $\Delta=M-A+\sum_i(s_i-s)_+$. To apply the estimate to $\Delta$, first remove **at most** $s$ labels per point, putting any extras back into the remaining list. This preserves $A$ and can only decrease $Q$. With this convention $\Delta=M-A$ exactly.

For example take the labels with individual error at most $m^{-1/4}$ from [the owner estimate](Concentrated-Owners.md#the-reduction), trimming at $s$ per point. If these leave $O(\sqrt{m/\log m})$ slots unfilled, (1) gives
$$
                     \Delta=O(\sqrt m/(\log m)^{1/4})             \tag{2}
$$
for $\Delta\ge0$. There is no restriction on the number of points carrying the removed labels. The argument charges the total **first moment** of the errors even if they concentrate at vertices where many labels move together.

## Moving a square charge to one corner

Fix a matched cube with $m$ coordinates in sign convention and two of the remaining antipodal signs $f,g$. Put $z=(f+\mathrm i g)/\sqrt2$. As in [the winding calculation](Cube-Winding.md#winding-on-the-squares), along each directed edge take an angle $w_i(x)$ for $z(x^i)/z(x)$ in $[-\pi,\pi]$. Use the unique shorter step when possible. For a half turn in direction $i$ use
$$
                  w_i(x)=\pi f(x)x_{t(i)}
$$
where $t(i)$ is any fixed other direction. This makes $w_i$ odd under flipping $i$ and invariant under full reversal. A square winds if its four oriented angles sum to a nonzero multiple of $2\pi$. Assign each winding square to **any one** of its corners. For $b(x)$ counting the squares assigned to $x$, we have
$$
                      1\le\sqrt2\,\pi^3\,\mathbb E\sqrt{b(x)}.   \tag{3}
$$

Use the operators $D_i,\mathcal L$ of [the cube estimate](Cube-Winding.md#a-cube-estimate-for-forms), and form
$$
 A_{ij}=D_i w_j-D_j w_i,\qquad
 P=\mathcal L^{-1}\sum_i D_i w_i,\qquad
 r_j=w_j-D_jP=\sum_i D_i\mathcal L^{-1}A_{ij}.
$$
Here $A_{ij}$ is odd under either flip and has absolute value at most $2\pi$, half the largest possible total absolute angle. Let $H_{ij}$ equal $A_{ij}$ only at the assigned corner and zero elsewhere, using the same corner for the two orders. Then
$$
 A_{ij}=4D_iD_jH_{ij},\qquad
 r_j=4D_j v_j,\quad v_j=\sum_i D_i\mathcal L^{-1}H_{ij},
$$
since $D_i^2=D_i$ and the operators commute.

The function $u=z\exp(\mathrm i P/2)$ is opposite at antipodes, has norm one and satisfies $|D_j u|\le |r_j|/2$. Integration by parts gives
$$
 1\le 2\,\mathbb E\sum_j |D_j v_j|\,|D_j\mathcal L^{-1}u|
    \le 2\,\mathbb E\sum_j |v_j|\,|D_j\mathcal L^{-1}u| .
$$
Indeed start with $1=\mathbb E\sum_j D_j\bar u\,D_j\mathcal L^{-1}u$. The second inequality uses that $|D_j\mathcal L^{-1}u|$ is unchanged by flipping $j$. Thus the extra derivative costs nothing in this pairing. Apply the pointwise gradient bound $\pi/2$ and then its vector-valued dual from [the same calculation](Cube-Winding.md#a-cube-estimate-for-forms). This gives
$$
  1\le\pi\,\mathbb E\sqrt{\sum_j |v_j|^2}
      \le\frac{\pi^2}{2}\mathbb E\sqrt{\sum_{i,j}|H_{ij}|^2}
      \le\sqrt2\,\pi^3\,\mathbb E\sqrt{b(x)}.
$$
This proves (3) without any invariance assumption on the assignment of corners.

## Which edge can pay

On a swap of points $a,b$ write $t$ for the number of removed labels owned by $a$ or $b$ whose **error sign** $f_c g_c$ changes. Write $k$ for the number of remaining labels changing on the swap. Call an edge charged if
$$
               (s-s_a)_++(s-s_b)_++t>0.
$$
All others will be called free. Each moving owner contributes a change except when its error sign changes. Thus
$$
       k\le 1+(s-s_a)_++(s-s_b)_++t.
$$
On a free edge at most one remaining label changes. If one changes, $s_a=s_b=s$, all the removed labels change exactly as their point indicators do, and $h$ changes. On a charged edge the upper bound for $k$ is at most twice the sum of the three terms defining the charge.

**A winding square has a charged edge.** Otherwise every side can move at most one label. For a nonzero winding all four sides must turn by a quarter circle in the same sense. The two labels thus alternate around the square. All removed error signs are constant on the square and all four moving points have precisely $s$ owners each. Both diagonals have full Hamming distance $4s+2$, with $h$ alternating on the sides. But the set obtained by taking both points of the first matching pair and neither of the second, keeping all the other choices, is adjacent to all four corners. Its $h$-color agrees with one opposite pair, giving distance at most $4s$ on that diagonal. This is impossible.

For direction $i$ at a vertex $x$ let $L_i$ be the set of changing remaining labels. For each winding square of a pair of labels $c,d$ make one of the following assignments.

* At a corner with incident directions $i,j$, charge to $i$ when this edge is charged, $c\in L_i$ and $d\in L_j$, allowing interchange of the names.
* At a corner with charged edge $i$ changing both labels, charge to this edge alone if the second axis of the square is $t(i)$.

These rules cover every winding. Without any simultaneous change the quarter turns alternate between the labels, giving the first rule at a charged edge. With a simultaneous change in direction $i$, that edge is charged. If either neighboring edge changes either label the first rule applies. Otherwise the opposite edge also changes both, with identical endpoint labels in the parallel orientations. The half-turn prescription gives zero circulation unless the other axis is $t(i)$, precisely the second rule.

## Summing over labels

At one corner put
$$
           T=\sum_{i\ {\rm charged}}|L_i|,\quad
           u_c=\#\{i\ {\rm charged}:c\in L_i\},\quad
           v_c=\#\{i\ {\rm free}:c\in L_i\}.
$$
Write $b_{cd}$ for the counts in (3) under these assignments. For the first rule with ordered labels, the two directions can be chosen in at most $u_c(u_d+v_d)$ ways. For the second, each charged direction has only one possible partner direction. By subadditivity of square roots,
$$
 \begin{aligned}
  \sum_{c<d}\sqrt{b_{cd}}
   &\le\left(\sum_c\sqrt{u_c}\right)^2
       +\sum_c\sqrt{u_c}\sum_d\sqrt{v_d}
       +\sum_{i\ {\rm charged}}\sqrt{\binom{|L_i|}{2}}\\
   &\le MT+T\sum_d\sqrt{v_d}+T .                               \tag{4}
 \end{aligned}
$$
Here use Cauchy–Schwarz for the square and integrality for the mixed term. The uniqueness of the other direction in the second rule avoids a factor of $\sqrt m$ for a simultaneous change.

Take a uniform corner and uniform compatible matching. Equivalently first take a uniform matching and then a uniform transversal. Since each point moves once and a flip preserves the uniform transversal measure,
$$
                           \mathbb E T\le2(A+2Q).
$$
Indeed an error sign changing at a moving owner requires an error at one endpoint. The expected sum of errors at the starting ends for all directions is $Q$, and likewise at the other ends.

We claim
$$
                  \mathbb E\left[T\sum_d\sqrt{v_d}\right]
                             \le\sqrt m\,\mathbb E T .             \tag{5}
$$
Fix the corner $X$ first. Form the $m$ by $m$ matrix of all possible exchanges of a point in $X$ and a point outside it. Keep only free entries changing a remaining label and write that label in the entry. Each row uses at most one distinct label. Indeed the endpoints of two different such exchanges in a row are adjacent by swapping their column points. Each column point has $s$ owners, and the removed error signs agree between the endpoints. If the two entries carried distinct labels the full Hamming distance would be at least $2s+2$. The same proof applies to columns.

Expand $T$ over the charged matrix entries used by the matching. Conditional on the use of any one such entry, the rest of the matching is a uniform bijection of the other $m-1$ rows with the other columns. If label $d$ occupies $r_d$ rows and $l_d$ columns of that remaining matrix, its expected count is at most $r_dl_d/(m-1)$. By Jensen and Cauchy–Schwarz the conditional expectation of $\sum_d\sqrt{v_d}$ is at most
$$
                \sum_d\sqrt{r_dl_d/(m-1)}\le\sqrt{m-1}.
$$
This proves (5). Combining (3), (4) and (5) gives (1).

## A test using just the swaps at each owner

In (1) one may replace $2Q$ by
$$
              R=\sum_{\text{removed }c}
                \Pr[f_c(X)=f_c(Y)\mid \text{the swap moves its owner}].
$$
Here the edge is uniform. Indeed, for a removed label the unique direction of the matching that moves its owner has just this conditional swap distribution. At that step a change of the error sign means that the label itself stays fixed. Thus the expected total of $t$ is exactly $R$, proving the sharper assertion. In particular if $s$ slots per point are filled, the best right side with $M=\Delta$ can be computed by minimum-cost bipartite matching between slots and distinct labels, using these conditional probabilities as costs.

The [finite checks](owner_winding.py) exhaust the two-label angles with the half-turn convention and test the corner identity on the cube. The estimate still has a term for the number of unfilled slots. To get an unconditional sub-square-root bound one would need to replace this term or prove that some choice of approximations makes both $A$ and $Q$ small.
