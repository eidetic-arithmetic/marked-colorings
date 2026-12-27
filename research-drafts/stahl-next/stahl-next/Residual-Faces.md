# Separation on faces of every matching cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Residual potential](Residual-Potentials.md#pointwise-separation-without-consistent-assignments) · [Path with fixed matched pairs](Local-Transfers.md#a-path-bound-with-fixed-pairs)

## Two bounds for product means

For the sign palette and the potential $u$ of
[the pointwise separation estimate](Residual-Potentials.md#pointwise-separation-without-consistent-assignments),
write $\widehat f(z),\widehat u(z)$ for their multilinear
extensions from the fixed matching cube to $[-1,1]^n$.
No choice rule for the unpaid label is needed beyond the
hypotheses there. If $z$ lies on a face of dimension $k$,
then
$$
          \|\widehat u(z)\|_1\ge
                  \Delta-\sum_i(1-|z_i|)\ge\Delta-k.           \tag{1}
$$
At the center of **every** such face,
$$
                       \|\widehat u(z)\|_1\ge\Delta-C\sqrt k.  \tag{2}
$$
The constant is absolute, uniformly in the whole palette,
matching and assignments. In fact at any point one can
replace $k$ in the last error of (1) by
$$
       C\sqrt{\#\{i:z_i=0\}}+
                        \sum_{i: z_i\ne 0}(1-|z_i|).           \tag{3}
$$

For the proof take independent signs $X_i$ of mean $z_i$.
The multilinear extension is expectation at $X$. The
[integral for the paid part](Residual-Potentials.md#pointwise-separation-without-consistent-assignments)
is a sum over directions $i$ of terms odd under flipping $i$,
each of pointwise sum norm at most $2s$. Hence
$$
          \|\widehat f(z)-\widehat u(z)\|_1
                                     \le 2s\sum_i|z_i| .        \tag{4}
$$
For each component, $1-|\widehat f_c(z)|$ equals twice
the minimum probability of error of a constant predictor.
Predict by the value at a most likely corner $x_0$ of the
product measure. The Hamming distance in the palette from
$x_0$ to $X$ is bounded by $2s+1$ times their input distance,
using the matching path. Twice the mean input distance is
$\sum_i(1-|z_i|)$. Subtract (4) to obtain (1).

At a face center use an independent uniform corner $Y$ of
the same face as predictor instead. Conditional on the set
$I$ of differing axes and the common bits off $I$, the
two choices on $I$ are uniform opposite transversals.
The [fixed matching path](Local-Transfers.md#a-path-bound-with-fixed-pairs)
on these pairs bounds the conditional mean palette distance
by $2s|I|+O(\sqrt{|I|})$. Since $\mathbb E|I|=k/2$, we obtain
$$
          N-\|\widehat f(z)\|_1\le 2sk+O(\sqrt k).
$$
Together with (4) this proves (2), including $k=0$.

For (3) keep the unbiased coordinates of $X$ and fix all
others to their most likely values, making $X'$. Compare
first to $X'$ along the changed directions as for (1),
then to an independent copy of $X'$ as for (2).
The resulting predictor is independent of $X$ and the
$2s$ terms cancel against (4).

## An image dimension test

For $1\le k<n$ with $k<\Delta$, the multilinear image under
$\widehat u$ of the $k$-skeleton of the matching cube
cannot lie in a union of finitely many linear subspaces
of dimension at most $k$. The same holds for the image of
any continuous odd map within uniform sum distance strictly
less than $\Delta-k$ of $\widehat u$ there.

Indeed by (1) the map in question misses zero. If its values
belong to such a finite union, a generic linear projection to
$\mathbb R^k$ remains nonzero on the image, since the
restriction can be taken injective on each of the given
subspaces. There is an odd continuous map from the unit
$k$-sphere to the $k$-skeleton. To see this take $n$ linear
forms on $\mathbb R^{k+1}$ any $k+1$ of which are independent.
On the sphere the $(k+1)$st smallest absolute value is bounded
away from zero. Divide all forms by that absolute value
and clip each result to $[-1,1]$. At most $k$ coordinates
are then strictly between the endpoints. Composition gives
an odd map from the sphere to $\mathbb R^k$ missing zero,
contradicting Borsuk–Ulam.

In particular on at least one $k$-face the vectors of
corner values $u(x)$ span dimension at least $k+1$, since
the multilinear extension on each face takes values in
their span. The stronger estimate (2) concerns face centers.
A bound there alone does not give nonvanishing on the
whole skeleton of dimension comparable to $\Delta^2$.
