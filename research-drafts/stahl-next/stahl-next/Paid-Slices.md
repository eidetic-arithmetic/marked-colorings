# Removing the paid coordinates by comparing endpoints

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The reduction

Let $N=2ms+\Delta$ binary labels on the $m$-sets of $2m$ points
be opposite at complements. Suppose $s$ is a nonnegative integer,
$\Delta\ge0$, and on every Johnson edge
$$
              D(X,Y)\le2s+\mathbf1_{h(X)\ne h(Y)}
$$
for a binary coloring $h$. The following reduction is uniform in
$s$. All constants are absolute.

Fix $\epsilon>0$ and $0<\eta<1/2$. If $\Delta\ge\epsilon\sqrt m$
along a sequence $m\to\infty$, there are slices on $n$-sets of
$2n$ points, $n\sim m$, with the following properties.

* The edge bound still holds. Each of the $2n$ points has $s$
  distinct designated labels, and the designated lists are
  disjoint. Their total probability of error against assigned
  signed point indicators is $o(\sqrt n)$.
* There is a disjoint list $F$ of $M=O(\sqrt n/\eta)$ further
  labels such that, for $z$ a uniform $n$-set on this ground,
  $$
          \Pr\left[D_F(z,z^c)<\epsilon\sqrt n/2\right]
                 \le \frac{C}{\epsilon\sqrt{\log(1/\eta)}}+o(1).
                                                                  \tag{1}
  $$
  The restricted labels need no longer be opposite at complements.

Thus a positive lower bound for the probability on the left of (1)
depending only on $\epsilon$,
valid for any fixed implied constant in $M=O(\sqrt n)$, suffices
to prove $\Delta=o(\sqrt m)$.

## Balancing without a large density change

Give every label a closest signed point as its owner, with error
$q_c$. By the [owner estimate](Concentrated-Owners.md#the-reduction)
and the [count of excess owners](Concentrated-Owners.md#counting-excess-owners),
$$
 \sum_c q_c\sqrt{\log(1/q_c)}=O(\sqrt m),\qquad
 \sum_i |s_i-s|=O(\sqrt m)
$$
where $s_i$ counts **all** owners at $i$ and the zero errors
contribute zero. Let $I$ consist of the points with $s_i\ne s$
and the owners of labels with $q_c>m^{-1/4}$. There are
$b=|I|=O(m^{3/4})$ such points. Choose $t=b+\lceil\sqrt m\rceil$
and put $n=m-t$. Choose a uniform $2t$-set $P$ containing $I$.
Call $P$ paid and its complement free.

Take independent uniform halves $\alpha$ of $P$ and $z$ of its
complement. The law of $X=\alpha\cup z$ after averaging over $P$
has density $O(1)$ relative to the uniform middle layer.
Indeed it is invariant under permutations fixing $I$ pointwise.
On any fixed membership pattern on $I$ the ratio of the two
probabilities is
$$
          \frac{\binom{2t-b}{t-a}}{\binom{2t}t}
          \frac{\binom{2m}m}{\binom{2m-b}{m-a}},
$$
where $a$ is its size. The ratio is largest for $a$ nearest
$b/2$, by the successive ratios of binomial coefficients.
There it is bounded by the central binomial estimates since
$b\le t$. Replacing either half by its complement preserves
the same law.

## Only the endpoint errors enter

Take $F$ to consist of the labels with $q_c>\eta$. Then
$M=O(\sqrt m/\eta)$, and for all sufficiently large $m$ their
owners are paid. Use all $2ns$ labels at free points as the
designated comparisons. Their total expected error under the
above sampling is $O(\sqrt{m/\log m})$ by the density bound.
The other $2ts+\Delta-M$ labels, those outside $F$ with paid
owners, have expected total error $O(\sqrt{m/\log(1/\eta)})$.
Write $e(X)$ for their number of errors at $X$.

Put $Y=(P\setminus\alpha)\cup z$. At fixed $P,z$ apply the
[sphere bound](Sphere-Coupling.md#the-square-root-range)
to the binary coloring on the paid halves. If $g$ is the least
number of changes on a shortest path from $X$ to $Y$ within
this layer, then
$$
                    D(X,Y)\le 2st+g,\qquad
                    \mathbb E_{\alpha}g=O(\sqrt t).
$$
Every paid point indicator changes between the endpoints,
so the contribution of the paid labels outside $F$ is at least
$2ts+\Delta-M-e(X)-e(Y)$. By antipodality the contribution
of $F$ is $M-D_F(X,Y^c)$. It follows that
$$
                   D_F(X,Y^c)\ge\Delta-g-e(X)-e(Y).             \tag{2}
$$
The two arguments on the left have the same paid half $\alpha$
and complementary free halves. The path need only control $g$.
There is no cost for the individual errors at its internal vertices.

Apply Markov's inequality to $g+e(X)+e(Y)$ to get (1) on
average over $P,\alpha$, since $\sqrt t=o(\sqrt m)$.
Except on a set of choices of $P,\alpha$ of probability $o(1)$,
the free designated error averaged over $z$ is at most
$\sqrt m/(\log m)^{1/4}$. Conditioning on these choices changes
the upper bound on the mean probability by $o(1)$. Choose one
of them attaining at most this conditional mean and restrict
all labels to the corresponding free slice.
