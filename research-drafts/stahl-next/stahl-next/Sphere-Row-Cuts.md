# A comparison of the cuts in a sphere step

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Let $P$ be a palette on the $m$-sets of $[2m]$, $m\ge2$, with $N$
names. Write $f_c$ for the indicator of membership of name $c$ and
$D$ for Hamming distance. Assume $f_c(X^c)=1-f_c(X)$ and, for some
binary coloring $h$, the edge bound
$$
      D(X,Y)\le 2s+\mathbf1_{h(X)\ne h(Y)}.                    \tag{1}
$$
The [palette condition](Loaded-Paths.md#theorem) gives this for a
putative saving, with $N=2ms+2d+1$.

## A bound for any partition of the names

Split the names arbitrarily into $H,L$. For each $c\in H$ choose a
point $i_c$. With $n=m+1$ and $S$ uniform among the $(m-1)$-sets,
put
$$
 Q_H=\sum_{c\in H}
    \Pr\big[f_c\text{ is constant on the extensions of } S
                  \mid i_c\notin S\big].
$$
This is at most twice the sum of the probabilities of error in
approximating $f_c$ by a signed point indicator at $i_c$, with any
choices of signs. Indeed compare the extensions by $i_c$ and by a
uniform alternative. Their marginals are uniform among the sets
containing and avoiding $i_c$, respectively. The two error probabilities
are equal by complementation, and one of the indicators must err when
$f_c$ agrees at the two extensions.

For fixed $S$ write $p_f$ for the probability that $f$ differs on
two uniformly chosen distinct extensions. Partition the extensions
by their $h$-values into blocks of sizes $a,b$. If $a,b\ge2$, set
$$
 R_f(S)=(x-y)^2-\frac{x(1-x)}{a-1}-\frac{y(1-y)}{b-1},
$$
where $x,y$ are the proportions with $f=1$ in the two blocks.
Set $R_f=0$ if either block has fewer than two elements. Define
$$
 A_L(S)=\max\left(0,\sum_{c\in L}R_{f_c}(S)\right),\qquad
 B_L=\mathbb E_S\sum_{c\in L}p_{f_c}\mathbf1_{R_{f_c}>0}.
$$
In particular a signed point indicator contributes nothing to $B_L$.

With $J_n=\sum_{r=1}^{n-1}1/\sqrt{r(n-r)}<\pi$, one has
$$
\begin{aligned}
 N-2ms
 &\le \frac{2m}{n}+Q_H+
      \sqrt{n/2}\,J_n\,\mathbb E_S\left[\sqrt{p_h}\min(1,A_L)\right]\\
 &\le \frac{2m}{n}+Q_H+\sqrt{n/2}\,J_n\,\sqrt{B_L}.              \tag{2}
\end{aligned}
$$
Thus a saving with $d$ comparable to $\sqrt m$ requires a nonvanishing
mean number of disagreements contributed by the remaining positive
$R$ names after **any** removals with $Q_H=o(\sqrt m)$. This criterion
alone does not exclude such a family.

## An auxiliary transition on the extensions

Use a random ordered pair of distinct extensions with uniform
marginals, invariant under interchange of the two entries and under
permutation within each block. For nonempty blocks let $z$ be its
probability of crossing between the blocks. The masses for pairs
inside the two blocks must be $a/n-z/2$ and $b/n-z/2$. The two
crossing directions have masses $z/2$ each. Each type uses the
uniform ordered pairs of that type. Write $K_z(f)$ for the
disagreement probability of $f$ in this transition, and $K_z(P)$
for the expected Hamming distance.

The transition exists at $z_0=2/n$, even when a block is a singleton.
When $a,b\ge2$, direct expansion gives
$$
                  K_z(f)=K_{z_0}(f)+(z-z_0)R_f.                 \tag{3}
$$
Indeed the crossing disagreement probability is $x+y-2xy$, while
the two internal disagreement probabilities are $2ax(1-x)/(a-1)$
and $2by(1-y)/(b-1)$. A singleton block forces $z=z_0$. On a
one-block row use only the uniform distinct pair and put $z_0=0$.

For every admissible $z\ge z_0$ and every nonconstant $f$ on this
row,
$$
                               K_z(f)\ge 2/n.                   \tag{4}
$$
A singleton cut has exactly this cost by the uniform marginals.
For two nonempty blocks the cost is separately concave in each
block count of ones, by the preceding formulas (a singleton block
has just two possible counts). If the first block is partially
filled, minimize in the second block at one of its endpoints.
After possibly reversing the cut the second block is empty. Now
minimize on the interval of first block counts from $1$ to $a$.
The endpoints give $2/n$ and $z$. The same applies with the
blocks exchanged. If neither block is partial, a nonconstant
cut costs $z$. For a single block the bound is immediate.

## Comparison along the spheres

In the [sphere construction](Sphere-Coupling.md#the-sphere-inequality)
at step $r$, average over the uniform center conditional on $S$.
The coupling there gives precisely the preceding exchangeable law
with $z=\Delta_r(a)$. We can increase it to
$z_r=\max(\Delta_r(a),z_0)$ by mixing with the independent choices
on the two sides of the sphere step. Indeed those choices average
to uniform distinct extensions with crossing probability
$p_h=2ab/(n(n-1))\ge z_0$. The mixing parameter depends only on $S,r$,
so the individual choices remain uniform also for fixed center.
The resulting couplings still concatenate to a shortest path to
the complement.

Replace all names in $H$ by point indicators at the chosen points,
giving a new antipodal palette $P'$. At each $z\ge z_0$, (4) implies
$$
     K_z(P')\le K_z(P)+E(S),\qquad
     E(S)=\frac2n\#\{c\in H:i_c\notin S,\ f_c\text{ constant on the row}\}.
$$
In fact a point indicator is constant or a singleton cut on the row.
Thus $m\mathbb E_S E(S)=Q_H$. First apply the inequality at $z=z_r$
and use (1). Then apply it at $z=z_0$ and use (1) and (3), observing
that the new point indicators all have slope zero. Taking the better
of the resulting bounds gives
$$
 K_{z_r}(P')\le 2s+z_0+E(S)+(z_r-z_0)\min(1,A_L(S)).
$$
The sum of the expected distances on the path is at least $N$,
since every indicator in $P'$ has opposite endpoint values. The
[hypergeometric variance estimate](Sphere-Coupling.md#the-square-root-range)
gives
$$
  z_r-z_0\le\Delta_r(a)\le\sqrt{\frac{n p_h}{2r(n-r)}} .
$$
This proves the first bound of (2). The sum $J_n$ is smaller than
the integral of $1/\sqrt{t(1-t)}$ over $(0,1)$ by comparison on
the two half intervals. Finally $R_f$ is at most the crossing
disagreement probability, so $p_h R_f\le p_f$ whenever $R_f>0$.
Use $\min(1,A_L)^2\le A_L$ and Cauchy–Schwarz for the second bound.
