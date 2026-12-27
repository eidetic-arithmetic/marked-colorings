# Beyond the quadratic range for marked Kneser prices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Cube collision theorem](Gaussian-Collision.md#a-cube-theorem-without-antipodality-of-the-labels) · [Concentration of owners](Concentrated-Owners.md#the-reduction) · [Finite checks](collision_checks.py)

## The price consequence

**Theorem.** For every fixed $C>0$ and all sufficiently large $d$, on $KG(2k+2,k)$ with $1\le d\le k$ and arbitrary nonnegative integral point weights $e_i$ of sum $W$, the exact price at demand $d+e(S)$ is
$$
                              2d+2+W
$$
if **either** $k\le C d^2$ **or** at most $C d^2$ points have positive weight. The constant $C$ can be arbitrarily large. This improves the [previous asymptotic constants](Two-Sphere-Rows.md#the-bound). It gives no explicit power gain over the quadratic range.

In fact take $m$-sets of $2m$ points and $N=2ms+\Delta$ binary labels, each opposite at complements, where $s$ is a nonnegative integer. Let $D$ count changed labels. Suppose for some binary $h$ that
$$
                 D(X,Y)\le 2s+{\bf1}_{h(X)\ne h(Y)}               \tag{1}
$$
on Johnson edges. Then, uniformly in $s$ and the labels,
$$
                              \Delta_+=o(\sqrt m).               \tag{2}
$$

To deduce the price, a saving gives [complementary middle palettes](Nine-Routes.md#the-median-components-carry-actual-palettes) in dimension $m=k+1$, with $W+2d+1$ names. Equalize the weights at $s$ by adding star names. The intersection and union inequalities there give (1) with $h$ the sign of the palette size minus half the total budget, and $\Delta=2d+1$. This contradicts (2) if $k\le C d^2$ and $d$ is large. For the support alternative first reduce the actual palettes by [median components](Nine-Routes.md#the-median-components-carry-actual-palettes) to dimension $\min(m,\lceil(Cd^2+1)/2\rceil)$ before equalizing. The upper bound uses the ordinary $d$-fold construction and the stars.

The proof of (2) uses the [sphere coupling](Sphere-Coupling.md#the-sphere-inequality) on a small set of marked coordinates. On the remaining slice a matched square carrying nonzero circulation can be assigned to a defect at a single corner. This gives an approximate gradient for each ordered pair of labels. [Restriction to a random sphere](Gaussian-Collision.md#random-two-spheres) then forces a near-collision at opposite corners. The labels restricted to a slice may have lost their antipodality entirely.

## A free slice with exceptional edges

Here is the estimate used on the remaining coordinates. Use $n$-sets of $2n$ points with $n\to\infty$, with $M\le B\sqrt n$ arbitrary sign labels where $B$ is fixed. Call some edges exceptional and the rest ordinary. Assume the following.

* An ordinary edge changes at most one label. At each vertex write this label in the entry of the exchange matrix for each ordinary edge changing a label. Rows index deletions, columns insertions. Each row and each column uses at most one distinct label.
* On a square of two disjoint exchanges with four ordinary sides, the changing labels cannot alternate between two distinct labels all the way around.
* For a uniform edge, the expected number of changed labels times the indicator of exception is $o(1/\sqrt n)$.

Then for every $\epsilon>0$,
$$
            \liminf\Pr_X[D(X,X^c)<\epsilon\sqrt n]
                               \ge\gamma_0(\epsilon)>0,           \tag{3}
$$
with $\gamma_0$ independent of $B$. Here $D$ counts just these labels.

Choose a uniform perfect matching and a uniform transversal. Equivalently choose a uniform vertex $X$ and a uniform matching from $X$ to its complement. On this cube write $L_i$ for the set of changing labels on the edge in direction $i$ out of $X$. Use the counts
$$
 \begin{aligned}
 T&=\sum_{i\ {\rm exceptional}}|L_i|,\qquad
 u_c=\#\{i\ {\rm exceptional}:c\in L_i\},\\
 v_c&=\#\{i\ {\rm ordinary}:c\in L_i\},\qquad
 Z=\sum_c\sqrt{v_c}.
 \end{aligned}
$$
Then $\mathbb E T=o(\sqrt n)$ by the edge assumption. As in [the estimate conditional on one matched edge](Owner-Winding.md#summing-over-labels),
$$
              \mathbb E[T Z]\le\sqrt n\,\mathbb E T,\qquad
              \mathbb E Z^4=O(n^2).                              \tag{4}
$$
For the first estimate expose one exceptional edge in the matching. On the remaining $(n-1)$-square matrix an ordinary label occupying $a$ rows and $b$ columns has expected count at most $ab/(n-1)$. Sum the square roots using disjoint row sets and disjoint column sets, then expand $T$ over exposed edges. Without exposure $\mathbb E[Z\mid X]\le\sqrt n$ by the same argument. A transposition of the matching changes $Z$ by at most four. Exposing the matching row by row thus gives martingale differences bounded by four, by coupling two choices with a transposition. The bounded-differences inequality, integrated for the fourth moment, gives the second assertion with an absolute constant.

### Circulation and simultaneous changes

Use the ordered pairs $c,d$ and the one-forms $w^{cd}$ of the [cube theorem](Gaussian-Collision.md#a-cube-theorem-without-antipodality-of-the-labels). Around a matched square, twice $A_{ij}^{cd}$ up to sign is the oriented sum of the four edge readings. This is, up to a constant factor, the signed area of the polygon of the two labels, by the midpoint integral of the first coordinate against the differential of the second. In particular the diagonal label pairs have zero circulation, and $|A_{ij}^{cd}|\le2$.

A square of nonzero area contains an exceptional side with nonzero displacement in these two labels. Otherwise the projected walk has sides that are zero or single bit changes. For nonzero area there must be four single changes alternating between the two labels, all ordinary, which was excluded. Any nonzero side of a quadrilateral of nonzero signed area has at least one adjacent side with nonparallel displacement. Indeed if both were parallel the fourth side would be parallel as well. Choose such a corner at the exceptional side, using the same choice in both orders of the axes. At this corner the exceptional side changes one of the two labels and the adjacent side changes the other, with the order chosen suitably. This also treats simultaneous changes.

Consequently the sum over ordered pairs of the Euclidean norms of the assigned arrays $H^{cd}$ at $X$ is bounded by
$$
     C_1\sum_{c,d}\sqrt{u_c(u_d+v_d)}
                    \le C_1(MT+TZ).                              \tag{5}
$$
Indeed count the two incident directions in both orders, using subadditivity of square roots, and use $\sum\sqrt{u_c}\le T$ and $(\sum\sqrt{u_c})^2\le MT$. By (4) the expectation is $o(n)$. The sum over ordered pairs of the square roots of the numbers of simultaneous changes, including equal pairs, is at most $Z+MT$. On ordinary edges only the diagonal contributes, and on exceptional edges use $\sqrt{\min(u_c,u_d)}\le\sqrt{u_c u_d}$ for integers. This expectation is also $o(n)$. Finally $\sum_c|D f_c|\le Z+T$ with cube gradients. These give all the moment and curvature estimates in (1) of the cube theorem.

### Maximum influence on a random matched cube

For an unordered point pair $a,b$ let $q_{c,ab}$ be the probability that a swap changes label $c$ conditional on the pair being separated in a uniform vertex. Put
$$
                  r_{c,a}=\frac1{2n-1}\sum_{b\ne a}q_{c,ab}.
$$
Then $\max_{a,b}q_{c,ab}\le 3\max_a r_{c,a}$. In fact multiply the $q$'s by the same separation probability $n/(2n-1)$ to get the unconditional change probabilities under transpositions. Use $(ab)=(at)(bt)(at)$ for distinct points and the union bound, since the intermediate vertices remain uniform. With identity transpositions assigned zero cost the inequality also holds for $t=a,b$. Average over all $t$.

At a uniform vertex, average the indicator of a change of label $c$ over the $n$ partners opposite a fixed point $a$. This has expectation $r_{c,a}$. In the ordinary entries the maximum of this average over points is at most the sum of the numbers of rows and columns occupied by $c$, divided by $n$. Summed over labels this is at most two. In exceptional entries bound the maximum by the total number of exceptional entries changing $c$, divided by $n$. On summing and averaging this gives $\mathbb E T$. Consequently
$$
                     \sum_c\max_{a,b} q_{c,ab}=o(\sqrt n).         \tag{6}
$$

For clarity we give the variance bound needed to pass from (6) to individual matched directions. On the $t$-sets of $2t$ points, take two independent transversals of the same uniform random matching. For any indicator of mean $q$ the covariance of the two readings is at most $q/t$ for $t\ge2$.

Indeed the conditional averaging operator is in the Johnson scheme. On level $j$ evaluate on the [pure-level product of differences](Concentrated-Owners.md#a-preliminary-bound-on-the-sum-of-errors) for $j$ disjoint pairs, at a set containing the first but not the second point of each. Conditional on this set, the matching is a uniform bijection $\pi$ from the chosen points to the others. Number both sides so that these $j$ pairs use equal indices. For the second transversal the normalized product is
$$
                   \prod_{i=1}^j (b_i+b_{\pi^{-1}(i)})/2
$$
with independent fair signs $b_i$ indicating retention of the first side. In the expansion, if the first summand is taken on indices $I\subseteq[j]$, the mean is zero unless $\pi(I)=[j]\setminus I$, when it is one. Thus on nonconstant levels the eigenvalue vanishes for odd $j$ and for even $j$ equals
$$
                   2^{-j}\binom{j}{j/2}/\binom{t}{j/2}\le 1/t .
$$
This gives the covariance bound by orthogonal decomposition.

Write $p_{c,i}$ for the influence on the matched cube for direction $i$ using pair $a,b$. Conditional on this pair in the matching, the influence averages the swap indicator over transversals of the other $n-1$ pairs. We may choose either orientation at $a,b$, since the change indicator is symmetric. Its mean is $q_{c,ab}$ and its variance is bounded by $q_{c,ab}/(n-1)$ by the preceding covariance. With $e_i$ the matched point pair this gives
$$
        \mathbb E\sum_{c,i}(p_{c,i}-q_{c,e_i})^2
              \le \frac{n+\mathbb E T}{n-1}=O(1),
$$
since the sum of all changes in the matching has mean at most $n+\mathbb E T$. By Cauchy–Schwarz the expected sum over labels of their largest absolute deviations is $O(\sqrt M)=o(\sqrt n)$. Together with (6) this proves the first hypothesis of the cube theorem in mean over matchings.

We may now restrict to a set of matchings of probability at least $1/2$ on which all the vanishing averages just obtained tend to zero uniformly and $\mathbb E[Z^4\mid\text{matching}]/n^2$ is bounded by an absolute constant. This uses Markov's inequality, taking vanishing thresholds sufficiently slowly. Apply [the cube theorem](Gaussian-Collision.md#a-cube-theorem-without-antipodality-of-the-labels) with $V_0=Z/\sqrt n,V_1=T/\sqrt n$ on each such sequence of matchings. Its conclusion is uniform there by taking a sequence approaching the infimum. Since the distance of two sign vectors in the sum of absolute differences is twice the Hamming distance, averaging proves (3).

## Separating the marked points

Suppose (2) fails. Along a sequence there are $\Delta\ge\eta\sqrt m$ with $\eta>0$ fixed. Give all labels owners and errors $q_c$ as in [Concentrated owners](Concentrated-Owners.md#the-reduction). We use
$$
       \sum_c q_c\sqrt{\log(1/q_c)}=O(\sqrt m),\qquad
       \sum_i |s_i^{\rm all}-s|=O(\sqrt m),                       \tag{7}
$$
where $s_i^{\rm all}$ counts all labels owned by $i$. For the second see [counting excess owners](Concentrated-Owners.md#counting-excess-owners). Fix $0<\delta<1/4$, to be chosen after $\eta$, and take three lists:
$$
        H=\{c:q_c>\delta\},\qquad
        L=\{c:q_c\le\delta\},\qquad
        L_0=\{c:q_c\le m^{-1/4}\}\subset L
$$
for large $m$. Write $Q_J=\sum_{c\in J}q_c$ and $s_i^J$ for the corresponding owner counts. In particular
$$
 |H|=O_\delta(\sqrt m),\quad
 Q_L=O\big(\sqrt m/\sqrt{\log(1/\delta)}\big),\quad
 Q_{L_0}=o(\sqrt m),\quad N-|L_0|=O(m^{3/4}).                      \tag{8}
$$
The constant for $Q_L$ is absolute. The error probabilities are at most $1/2$ by choice of signs.

Let $I$ contain exactly the points with $s_i^L\ne s$ or $s_i^{L_0}\ne s$. Then $|I|=O(m^{3/4})$ by integrality, (7) and (8). Let $t=\max(2|I|,\lceil m^{3/4}\rceil)$, $n=m-t$, and choose a uniform $2t$-set $R$ containing $I$. Take independent uniform halves $Y\subset R$ and $X\subset R^c$, writing $Y'=R\setminus Y$, $X'=R^c\setminus X$.

Each of $Y\cup X,Y'\cup X,Y\cup X'$ has probability density bounded by an absolute constant against a uniform $m$-set. To see this, condition on the membership pattern of $I$ and use symmetry on its complement. If $l=|I|$ and $j$ of these points are present, the ratio for that specified pattern is
$$
                 \frac{\binom{2t-l}{t-j}/\binom{2t}t}
                      {\binom{2m-l}{m-j}/\binom{2m}m}.
$$
It is maximized at a central $j$: the ratio of successive terms is
$(t-j)(m-l+j+1)/((t-l+j+1)(m-j))$, at least one up to the middle and at most one afterwards. At the middle the bound follows from the usual central binomial estimates since $l\le t/2$. Thus for any list $J$ the expected count of errors at one of these vertices is $O(Q_J)$ with absolute constant.

### Complement the marked half first

For fixed $R,X$, on the $t$-sets of $R$ use the coloring $Y\mapsto h(Y\cup X)$. Let $G$ be the minimum number of changes on a shortest path from $Y$ to $Y'$. The [sphere inequality](Sphere-Coupling.md#the-sphere-inequality) applies to arbitrary signs, so $\mathbb E G=O(\sqrt t)=o(\sqrt m)$. By (1) the full endpoint distance is at most $2st+G$. Labels from $L$ account for at least
$$
                    \sum_{i\in R}s_i^L-E_L(Y\cup X)-E_L(Y'\cup X)
$$
of that distance, where $E_J$ counts errors among the labels in $J$ at the argument. This compares **endpoints only**, regardless of how the path uses vertices in error. Since $s_i^L=s$ outside $R$ we have $\sum_{i\in R}s_i^L=2st+\Delta-|H|$. The complement of $Y'\cup X$ is $Y\cup X'$. Thus by antipodality, on the labels of $H$,
$$
 D_H(Y\cup X,Y\cup X')
      \ge\Delta-G-E_L(Y\cup X)-E_L(Y'\cup X).                      \tag{9}
$$
In particular
$$
 \limsup\Pr[D_H(Y\cup X,Y\cup X')<(\eta/2)\sqrt n]
             \le\frac{C_2}{\eta\sqrt{\log(1/\delta)}}             \tag{10}
$$
for an absolute $C_2$, by (8) and Markov's inequality.

### Keep the marked half fixed

Now fix $R,Y$ and vary the half $X$ of $R^c$. On this slice **use only $L_0$ to certify edges**, while still reading the labels of $H$. Every free point has exactly $s$ owners in $L_0$. Call an edge exceptional if some label of $L_0$ owned by a moving point changes its error sign. If the number of such changes is $b$, at least $2s-b$ labels in $L_0$ change. The number of changing labels of $H$ is then at most $1+b$, at most $2b$ on exceptional edges.

On an ordinary edge changing a label of $H$, equality holds at $2s+1$. In particular $h$ changes and the error signs of **all** labels of $L_0$ are constant across this edge. This gives both ordinary-edge conditions of (3) by the [exchange matrix and square arguments](Owner-Winding.md#which-edge-can-pay). Explicitly, two different labels in a row or column give adjacent endpoints with distance at least $2s+2$ because the error signs agree and $2s$ owners move. For an alternating square both diagonals have distance at least $4s+2$. The extra vertex taking both points of one exchange and neither of the other is adjacent to all corners. Its $h$-value agrees with one diagonal, giving distance at most $4s$ on that diagonal.

For a uniform edge in this slice each free point moves with probability $1/n$ conditional on either endpoint. A changing error sign requires an error at one endpoint. Consequently, after averaging over $R,Y$, the expected number of changed $H$-labels times the indicator of exception is at most
$$
              \frac4n\,\mathbb E E_{L_0}(Y\cup X)
                          =O(Q_{L_0}/n)=o(1/\sqrt n).
$$
By Markov's inequality the same little-oh bound holds uniformly on a collection of slices of probability tending to one. We have $|H|\le B_\delta\sqrt n$ for a fixed $B_\delta$ since $t=o(m)$. Apply (3) on those slices, taking a sequence approaching the infimum as before. The lower limit of the probability in (10) is at least $\gamma_0(\eta/2)>0$, **independent of $\delta$**. Choosing a fixed sufficiently small $\delta$ contradicts (10). This proves (2) and the price theorem.

The different thresholds have separate jobs. The comparison on $R$ allows a small fixed fraction of $\sqrt m$ in endpoint errors. The ordinary-edge comparison on $R^c$ needs vanishing normalized error, obtained by using only $L_0$. Using $L$ in both arguments would leave a gap.

[Finite checks](collision_checks.py) cover the signed square calculation, two-transversal eigenvalues, smoothing and projection identities, and the balanced sampling ratios. The limiting statements use the proofs above.
