# The cost of predicting a moved direction across noise scales

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Uniform pointwise errors](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem) ·
[Error transversals](Error-Transversals.md#a-cube-theorem)

## A noise inequality with a choice of directions

Let $X$ be uniform on the $n$-cube. Form $Y$ by flipping each
bit independently with probability $p$. Let $\mathcal A$ be
an event on $X$ of probability $a>0$. For each $Y$ select
at most $K\ge1$ directions, allowing the selection to depend
also on $p$. Suppose for every $p\in[p_0,p_1]$,
$0<p_0<p_1\le1/(16K)$, that
$$
    \Pr(\text{at least one selected direction moved}
                          \mid X\in\mathcal A)\ge1/2 .
$$
Then for an absolute $c>0$,
$$
                   a\le \exp(-c\log^2(p_1/p_0)).                 \tag{1}
$$
The point of using many rates is that a single rare event
can make the moves very predictable at one particular rate.

Use uniform probability on the cube for all expectations
below unless otherwise specified. Write
$$
 g_p(y)=\Pr(X\in\mathcal A\mid Y=y)/a,\qquad
 \mathcal E(p)=\mathbb E\,g_p\log g_p .
$$
Then $g=g_p$ is positive, with mean one. Write $g_i(y)=g(y^i)$
for the value after flipping direction $i$. Differentiating
the independent bit kernels and symmetrizing gives
$$
    -\mathcal E'(p)=\frac{1}{2(1-2p)}
             \sum_i\mathbb E(g_i-g)\log(g_i/g).                \tag{2}
$$
Indeed $(1-2p)g'_p=\sum_i(g_i-g)$ by differentiating one
coordinate at a time.

Given $Y=y$ and $X\in\mathcal A$, the probability that
coordinate $i$ moved is
$$
         \frac{p((1-p)g_i-pg)}{(1-2p)g}
                           \le 2p\,g_i/g .                      \tag{3}
$$
To see the identity condition on all noise except in
coordinate $i$. The two possible values before this last
averaging are recovered from $g,g_i$ by inverting the
two by two bit kernel.

Let $S(y)$ be the selection. The hypothesis and (3) give
$\mathbb E\sum_{i\in S(y)}g_i\ge1/(4p)$, since $Y$ has
density $g$ under the conditioning. The terms with
$g_i/g<1/(8Kp)$ contribute at most $1/(8p)$ to this sum.
Keep just the remaining terms in (2), where $g_i\ge2g$.
It follows that
$$
           -\mathcal E'(p)\ge \frac{1}{32p}\log\frac{1}{8Kp}
                       \ge\frac{1}{32p}\log\frac{p_1}{p}.
$$
Since $0\le\mathcal E(p)\le\log(1/a)$, integration proves
(1) with $c=1/64$.

## Sublinear distance at every weight

Suppose $2sn+3$ sign labels on the $n$-cube are opposite at
opposite corners and Hamming distance on edges is at most
$2s+1$, where $s$ is any nonnegative integer. Write $r$
for the first distance with excess at least three above
$2s$ times input distance. Then
$$
                    r\le n^{2/3}\exp(O(\sqrt{\log(2n)})).        \tag{4}
$$
This holds uniformly in $s$. It also holds for the Johnson
graph of $n$-sets of $2n$ points, by using any matching cube,
and hence for [all marked extensions](Opposite-Slices.md#two-distances)
at demand $1+e(C)$.

Use $K\ge n/r$, $h=r^2/(4n)$, the error sets $T$ and
the short lists from the [small diameter calculation](Rare-Error-Entropy.md#classes-of-small-diameter).
Thus $K=O(n/r)$, each error set has size at most $K$ and
there are at most $K$ short directions. Suppose
$$
             r\ge n^{2/3}\exp(B\sqrt{\log(2n)})
$$
with $B$ a sufficiently large absolute constant. It suffices
to contradict this for large $n$. In particular
$h\gg K+\log(2n)$ with ratio tending to infinity, and
$$
        p_0=100\log(2n)/h,\qquad p_1=1/(64K),\qquad
               \log(p_1/p_0)\ge 2B\sqrt{\log(2n)} .
$$
The last inequality uses $h/K\gg r^3/n^2$.

Call an error name rare if it occurs with probability
at most $e^{-h/4}$ under the uniform measure. Take
$\mathcal A$ to be the event that $X$ does **not** have
exactly one rare error. We claim $a=\Pr(\mathcal A)<n^{-3}$.
Suppose otherwise. For every $p_0\le p\le p_1$, by the
[shared set lemma](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions),
$$
       \Pr\big(|T(X)\triangle T(Y)|\le2\mid\mathcal A\big)
                                     =O(n^{-7}).
$$
For the selected directions at $Y$ take the owners of
its errors.

Conditional on $\mathcal A$, the number of moves is still
binomial of mean at most $r/64$. Thus the chance of at least
$r$ moves is at most $1/64$. The chance of moving a short
direction or the owner of an error at $X$ is at most
$2Kp\le1/32$, by conditioning on $X$.

Outside these events some selected direction at $Y$ must
have moved. Otherwise the moving lists spend the entire
baseline and changes in the error sets require at least
three more units at distance below $r$. This proves the
hypothesis for (1). Hence $a\le\exp(-B^2\log(2n)/16)<n^{-3}$
by taking $B$ large, a contradiction.

Label each vertex by its unique rare error, using a special
symbol on $\mathcal A$. Its entropy is at least $(1-a)h/4$.
By cube edge isoperimetry this is at most $\log 2$ times
the mean number of incident edges changing the symbol.
An edge between vertices outside $\mathcal A$ that changes
the symbol needs a short direction or an error on the moving
direction at an end. Otherwise two static changes exceed
the edge bound. Thus that mean is at most $3K+2na$,
counting all edges meeting $\mathcal A$ by their endpoints.
This contradicts $h/K\to\infty$, completing (4).
