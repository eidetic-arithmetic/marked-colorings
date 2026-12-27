# Coupling every radius of the same centered row

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## What has to be realized together

Suppose an antipodal two-coloring $h$ of the $m$-subsets of
$2m$ points, $m\ge2$, has no one-change geodesic to a complement.
Use the [symmetric centered labels](Centered-Rows.md#four-labels-with-exact-complement-symmetry)
$f(X,Y)\in\{0,1,2,3\}$. Use four functions of this label,
$$
      1,\qquad p=(-1)^f,\qquad a=1-2{\bf1}_{f\ge2},
               \qquad c=pa.                                      \tag{1}
$$
The sign $p$ is the product of the signs at the two arguments.
Complementing one argument negates $p,a$ and preserves $1,c$.

Fix $Y$ momentarily. Identify $X$ at distance $r$ with two
$r$-sets $D=Y-X,\ E=X-Y$, in different $m$-point pools. The
following tests involve only counts of four labels in rows, the
ordinary color spectrum, and auxiliary positive semidefinite
matrices indexed by radii and label functions.

* The matrices for the two pools must [give all two-site moments](#two-pools)
  on concentric spheres, including adjacent sites and sites on
  different spheres. Their entire $p,p$ part is prescribed.
* [Changing the center](#changing-the-center) equates the $a,p$
  moments with the $c,p$ moments at a different radius.
* [A single matrix inequality per degree](#the-exchange-matrix)
  couples all these radii to the colors of neighbors obtained by
  deleting a specified point. It uses the **same** neighbor set
  at all radii, even when the available statistics record only a
  random intersection with that set.

The last test refines the [row variance bound](Centered-Rows.md#a-variance-bound-tying-the-sides-together).
The identities and inequalities below hold for every $m$. They
are necessary conditions, and do not assert that a collection
of matrices passing them has an underlying coloring.

## A normalization across different slices

Write $(x)_j=x(x-1)\cdots(x-j+1)$, with $(x)_0=1$. For
$d\le\min(r,m-r,s,m-s)$ put
$$
 Z_d(r,s;i)=
 \frac{\displaystyle\sum_{b=0}^d(-1)^b\binom db
 (i)_{d-b}(m-r-s+i)_{d-b}(r-i)_b(s-i)_b}
 {\sqrt{(r)_d(m-r)_d(s)_d(m-s)_d}}.                              \tag{2}
$$
Set $l_d=\binom md-\binom m{d-1}$ with $\binom m{-1}=0$.

On one $m$-point pool there is a common space of dimension $l_d$
with unit vectors $v_d(S)$ for all $d\le |S|\le m-d$ such that
$$
 \langle v_d(S),v_d(T)\rangle=Z_d(|S|,|T|;|S\cap T|).
$$
On every one of these slices the coordinates of
$\sqrt{l_d}\,v_d$ in an orthonormal basis are orthonormal
functions for uniform measure. Taking all available degrees
gives an orthonormal basis of functions. Also
$v_d(S^c)=(-1)^d v_d(S)$, with complement in this pool.

Here is a proof including the alignment. Take one coordinate for
each ordered list of $d$ oriented pairs of distinct points, all
$2d$ points different. For $|S|=r$ take the product of the $d$
differences of membership indicators and divide by
$\sqrt{2^d(r)_d(m-r)_d}$. The number of lists with nonzero numerator is
$2^d(r)_d(m-r)_d$. A pair must cross
both cuts to contribute to an inner product. Sorting the pairs
by agreement or disagreement of their positive ends gives (2).
For fixed $d$ the vectors span the same space for all $r$.
Indeed summing over the $d$-subsets of a fixed $r$-set gives
a positive multiple of its vector. Conversely summing over the
$r$-supersets of a fixed $d$-set gives a positive multiple of
its vector. In either direction a pair with both ends on the
same side cancels by transposition.

On one slice the coordinate functions of different degrees are
orthogonal. Expand a lower degree product into monomials. A pair
of the higher product avoids the monomial, so transposing its
ends cancels the average. The Gram matrices of the unit vectors
at the available degrees are therefore nonzero with mutually
orthogonal ranges. Each is invariant under permutations, hence
depends only on intersection size. The space of invariant
matrices has dimension $\min(r,m-r)+1$, exactly the number of
these Gram matrices. They span that space, including the identity.
Thus they are scalar multiples of orthogonal projections summing,
after rescaling, to the identity. Subtracting the total dimensions
on slices $d,d-1$ gives $l_d$ for the new space, since every
earlier dimension is unchanged. Trace gives the normalization.


## Two pools

Take $Y$ uniform and choose $X,Z$ at distances $r,s$ from $Y$,
uniformly given the two intersection sizes
$$
 i=|(Y-X)\cap(Y-Z)|,\qquad j=|(X-Y)\cap(Z-Y)|.
$$
For $u,v$ among (1), let $C_{uv}(r,s;i,j)$ denote the mean of
$u(X,Y)v(Z,Y)$ in this experiment.

**Theorem.** For each ordered bidegree $(d,e)$ there is a
positive semidefinite matrix $M_{de}$ on indices $(r,u)$ with
$\max(d,e)\le\min(r,m-r)$ such that
$$
 C_{uv}(r,s;i,j)
       =\sum_{d,e} Z_d(r,s;i)Z_e(r,s;j)
                        M_{de}[(r,u),(s,v)].                    \tag{3}
$$
Only degrees available at both radii are summed. We have
$M_{de}=M_{ed}$. Complementing $X$ identifies the row $(m-r,u)$
with $(-1)^{d+e}\epsilon_u$ times the row $(r,u)$, where
$\epsilon_p=\epsilon_a=-1$ and $\epsilon_c=\epsilon_1=1$.

Indeed, for each $Y$ let $U_{r,u}^{de}(Y)$ be the coefficient
vector of $u(X,Y)$ at bidegree $(d,e)$ in the product basis
of the two pools. Equivalently it is the mean over $X$ on this
sphere of
$$
       u(X,Y)\sqrt{l_dl_e}\ v_d(Y-X)\otimes v_e(X-Y).
$$
Take the Gram matrix of these vectors averaged over $Y$. To
check (3), first sample $X,Z$ independently on their spheres.
The expectation of $C_{uv}$ times the two indicated kernels is
then the corresponding matrix entry divided by $l_dl_e$. The
products of kernels in (3) are orthogonal with squared norms
$1/(l_dl_e)$, by the one-pool normalization. Their number equals
the number of possible pairs $(i,j)$, proving the expansion.
Complementing all three sets interchanges the pools without
changing the labels. Complementing only $X$ uses the one-pool
complement rule in both pools. This proves the symmetries.

In particular put $t=r+s-i-j$. Then
$$
              C_{pp}(r,s;i,j)=\sum_{\ell\ {\rm odd}}
                                 \lambda_\ell Q_\ell(t),         \tag{4}
$$
where $\lambda_\ell$ is the squared norm of the degree-$\ell$
part of $(-1)^h$ and $Q_\ell$ is the
[distance multiplier](Twenty-Points.md#distance-averages-on-a-slice)
on $m$-sets of $2m$ points. This follows by canceling the two
signs at $Y$. Conditional on $r,s,i,j$, the pair $X,Z$ is
uniform at distance $t$. Only odd degrees occur by antipodality,
and $\sum\lambda_\ell=1$. Thus (4) specifies all the $p,p$
entries of the Gram matrices by orthogonality.

## Changing the center

The same triple with $X,Y$ interchanged gives
$$
                  C_{ap}(r,s;i,j)=C_{cp}(r,t;r-j,r-i).          \tag{5}
$$
Indeed $a(X,Y)p(Z,Y)=c(Y,X)p(Z,X)$, since $f$ is symmetric
and $p(X,Y)p(Z,X)=p(Z,Y)$. At the new center $X$ the two
intersection sizes are $| (X-Y)-Z |$ and $|(Y-X)\cap Z|$.
The triple remains uniform subject to its new parameters
because this transformation is invertible. Equation (5) uses
the *entire* center symmetry, even for $s$ far from $r$.

Here is how to read the first moments of (3) directly in the
[centered rows](Centered-Rows.md#coupling-the-rows-through-a-common-edge).
Take $X,Z$ to be the selected extensions and $Y$ the row center.
Selecting one extension gives $(r,r;r,r)$ in (3). Two distinct
extensions at the same distance give $(r,r;r-1,r)$ or
$(r,r;r,r-1)$, with identical answers by pool symmetry. Selecting
one nearer and one farther extension gives $(r,r+1;r,r)$.
Thus the counts on the two sides determine these entries by
sampling without replacement. The following matrices use more
of the same counts.


## The exchange matrix

For $i\in Y$ let $N_i$ consist of the $j\notin Y$ for which
$h(Y-i+j)\ne h(Y)$. Write $b_i=|N_i|$ and $P_b=\Pr(b_i=b)$ for
uniform $Y,i$. At radius $0<r<m$ put
$$
  L_{r,i}(D)=\frac{m{\bf1}_{i\in D}-r}{\sqrt{r(m-r)}},\qquad
  H_{r,i}^e(E)=\sqrt{l_e}\,Z_e(b_i,r;|N_i\cap E|).
$$
Use only $e\le r\le m-e$ and columns $e\le b\le m-e$ with
$b_i=b$ in terms involving $H^e$. For $d=0,1$ define
$$
 V^d_e[(r,u),b]=
   \mathbb E_{Y,X,i}\left[
   {\bf1}_{b_i=b}\, u(X,Y)L_{r,i}(D)^d H_{r,i}^e(E)\right].        \tag{6}
$$
Here $X$ is uniform at distance $r$ and $i$ independently
uniform in $Y$ given $Y$.

**At every degree $e$,**
$$
 \begin{pmatrix}
 M_{0e}&0&V^0_e\\
 0&M_{1e}&\sqrt{m-1}\,V^1_e\\
 (V^0_e)^\top&\sqrt{m-1}\,(V^1_e)^\top&\operatorname{diag}(P_b)
 \end{pmatrix}\succeq0,                                          \tag{7}
$$
where the two main blocks use the radii in (6). This includes
the case $e=0$. Each block may be restricted to any subset of
its rows and corresponding columns.

To compute (6) at distance $r$, take the row on extensions of
$S=Y-i$ with center $X$ and distinguish the extension $Y$.
If $i\in D$ it is a farther extension at row parameter $r$.
Otherwise it is a nearer extension at parameter $r+1$. The two
cases have probabilities $r/m$ and $(m-r)/m$. Within each case
this is uniform row sampling followed by a uniform extension
on the indicated side. Count all labels of parity opposite to
$f(X,Y)$ to get $b_i$, and just the nearer ones of that parity
to get $|N_i\cap E|$. Indeed the nearer extensions use points
of $X-S$, and $i$ itself contributes nothing. Thus all entries
of the rightmost column of blocks follow from row counts. If
only one of the two row laws is kept, its corresponding linear
combination of $V^0_e,V^1_e$ can still be imposed.

For the proof, the coefficient vector of $H_{r,i}^e$ in degree
$e$ is the unit vector $v_e(N_i)$, independent of $r$. Likewise
$L_{r,i}$ has coefficient vector $v_1(\{i\})$ in degree one,
by (2). Let $w_i^0=1,\ w_i^1=v_1(\{i\})$. Form two families
of vectors depending on $Y$,
$$
 B_b^d=\frac1m\sum_{i\in Y:\ b_i=b}
                   w_i^d\otimes v_e(N_i),\qquad d=0,1.
$$
The averaged inner products of $U_{r,u}^{de}$ with $B_b^d$
are (6). Write $\Gamma^d$ for the averaged Gram matrix of
the $B_b^d$. We have
$$
              \Gamma^0+(m-1)\Gamma^1=\operatorname{diag}(P_b)
$$
since $1+(m-1)\langle w_i^1,w_j^1\rangle=m{\bf1}_{i=j}$.
Take the orthogonal direct sum of the two coefficient spaces.
Use the vectors $U^{0e}$ in the first summand, $U^{1e}$ in
the second, and $B_b^0\oplus\sqrt{m-1}\,B_b^1$ in both.
Averaging their Gram matrix proves (7).

## A consequence for a rare neighbor count

For instance, fix $b$ and choose any real coefficients $z_{ru}$.
Write $z$ for their column. Then
$$
     (z^\top V^0_e[:,b])^2
       \le P_b\,z^\top M_{0e}z,\qquad
     (m-1)(z^\top V^1_e[:,b])^2
       \le P_b\,z^\top M_{1e}z.                                \tag{8}
$$
If a linear combination has zero energy in one degree, the
corresponding conditional correlation vanishes separately at
**every** neighbor count, however small its probability. For
the parity label alone the two energies in (8) are already
determined by (4). The stronger joint test (7) requires the
different functions, radii and both pools to fit in the same
diagonal budget.


For clarity one recovers the earlier variance bound as follows.
Fix $r$ and expand a scalar profile $w(b_i,|N_i\cap E|)$, for
each $b_i=b$, in the $H^e_{r,i}$ with coefficients $t_{eb}$.
These functions form an orthonormal basis for the intersection
count, by (2) and the number of its possible values. Sum (7)
over $e$ after contracting the last block against $t_{e\cdot}$,
using zeros for unavailable counts. In each of the first two
diagonal blocks enlarge the sum to the sum of **all** bidegrees
at $r$. This adds positive semidefinite matrices. Both blocks
are now the second moment matrix of (1) and the last diagonal
entry is $\mathbb E w^2$. The two cross columns are the moments
against (1) of the mean of $w$ over $i$, and of $\sqrt{m-1}$
times the mean of $L_{r,i}w$. Since (1) spans all functions
of the label, projection gives the bound on the sum of squares
of their conditional expectations given the label. The mean of
$L_{r,i}w$ is $\sqrt{r(m-r)}/m$ times the difference of means
on $D$ and $Y-D$. This is precisely
[the variance inequality](Centered-Rows.md#a-variance-bound-tying-the-sides-together)
for that label, including vector profiles by testing each
linear combination.
