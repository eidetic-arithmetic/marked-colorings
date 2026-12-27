# Short flows in the graph of corrected palette values

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Two frequent labels at a corner](Frequent-Corners.md#keeping-a-small-support-at-the-charged-endpoint) · [Corrected signs](Palette-Waist.md#the-estimate)

## Intrinsic paths

Take the sign palette $f$, comparisons $g$ and corrected
values $Y=(f-g)/2$ of the
[waist estimate](Palette-Waist.md#the-estimate) on a fixed
matching cube. The labels need not be opposite in this
argument. Put $Q=\mathbb E_x\sum_i e_i(x)$ as there, where
$e_i$ counts comparison errors of the designations of pair
$i$. Call an edge $x,x^i$ clean when $e_i(x)+e_i(x^i)=0$.

Make a graph with vertices the values of $Y$. Insert an edge
for each pair of different values joined by a cube step.
Give it a nonnegative length, the same wherever it occurs,
and use the induced shortest path distance $d$. Write
$l_i(x)=d_{\rm edge}(Y(x),Y(x^i))$ for the chosen length,
zero on stays. Assume that every clean edge has length at
most one. Define
$$
            W=\mathbb E_x\sum_{i\ {\rm unclean}}l_i(x).
$$
Write $P(x)$ for the number of inactive saturated directions
in [the corner estimate](Frequent-Corners.md#the-endpoint-comparison),
and $p=\mathbb E_x P(x)$. For uniform $X$, let $X'$ be
either its opposite or an independent uniform corner. Then
$$
              \mathbb E d(Y(X),Y(X'))
                       \ll \sqrt{1+p+Q}+W .                   \tag{1}
$$
For instance, using sum lengths gives $W\ll Q$. One can
also give length zero to pairs admitting any unclean step
and one to all others. Then even if the unclean steps
involve very many changes, the bound on the number of
remaining steps needed is $O(\sqrt{1+p+Q})$ in expectation.

Here an intrinsic path may switch freely between cube
corners with the same corrected value. A local version
requires only the following switches. Identify corners
joined by a stay, and identify any two neighbors of a
corner reached from it by clean steps giving the same
corrected value. Use the equivalence relation they
generate and work with this graph of classes instead.
Again take one length for each pair of adjacent classes
and assume the bound one on clean steps. Then (1) holds
for these endpoints and lengths too. This gives a path
made of cube steps and the specified local moves. It need
not be a shortest path in the original cube.

## A linear choice of real flows

For either graph write $y(x)$ for the vertex representing
$x$, and $\mu$ for the image of uniform measure. Fix one
orientation of each graph edge and give real edge chains
the mass norm $\|b\|=\sum_e l_e |b_e|$, allowing a seminorm.
The boundary of an oriented edge is the point mass at its
head minus the point mass at its tail. We construct chains
$\Pi(x)$ satisfying
$$
 \partial\Pi(x)=\delta_{y(x)}-\mu,\qquad
 \mathbb E_x\|\Pi(x)\|\ll \sqrt{1+p+Q}+W.                       \tag{2}
$$
Thus $\Pi(x)-\Pi(z)$ has the required boundary for **every**
pair of endpoints and these flows add exactly along
compositions. In particular (1) follows by testing against
distance to the starting vertex and using the triangle
inequality. In fact it holds for any pair with uniform
marginals.

Write $D_i=(I-\operatorname{flip}_i)/2$ and
$\mathcal L=\sum_i D_i$, with inverse zero on constants.
Let $b_i(x)$ be half the oriented edge from $y(x^i)$ to
$y(x)$, zero on stays, and put
$$
                     \Pi=\mathcal L^{-1}\sum_i D_i b_i.
$$
The boundary identity follows by applying the boundary
first and using $D_i^2=D_i$. The chains have mean zero.
This construction respects any symmetry of the cube by
signed permutations inducing a graph automorphism.

## Estimating the mass

Charge each cube edge to one end only. Let $A_i(x)=b_i(x)$
at this end, zero at the other. Since $b_i=2D_i A_i$,
the [first moment cube bound](Cube-Winding.md#a-cube-estimate-for-forms)
applied separately on each graph edge gives
$$
           \mathbb E\|\Pi\|\le
                \frac{\pi}{2}\mathbb E\sum_e l_e\sqrt{m_e(x)},
$$
where $m_e$ counts incidences of this graph edge charged at
$x$. Charge unclean steps arbitrarily and count them
individually, at expected cost at most $W$ inside this last
expectation.

A clean nonstay is an inactive saturated step. Indeed the
designations at its moving pair are correct at both ends
and use all $2s$ changes of the baseline, so just one other
label changes. Apply the
[two-label charge](Frequent-Corners.md#keeping-a-small-support-at-the-charged-endpoint)
at $T=0$ to these steps. At a fixed corner, clean nonstays
with the same changed label outside the designations of
their respective moving pairs give exactly the same
corrected neighbor. Hence they also give a single graph
edge in either construction. The retained charges therefore
cost at most $\sqrt{2P(x)}$ inside the last expectation.
For the remainder the sum of square roots is at most
$C(1+\sqrt{B(x)})$ there by that result, since merging
counts can only decrease this sum. As $\mathbb E B\le4Q$,
Jensen proves (2).

For the sum length example, an unclean edge has length
at most $1+2(e_i(x)+e_i(x^i))$ as in the
[clean square argument](Palette-Waist.md#clean-squares-and-a-planar-form).
This proves the stated estimate on $W$.
