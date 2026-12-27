# Resampling both ends inside an exceptional set

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[Small classes and the shared set lemma](Rare-Error-Entropy.md#classes-of-small-diameter) ·
[The multiscale bound](Noise-Posteriors.md#sublinear-distance-at-every-weight)

## The bound

Let $s$ be a nonnegative integer. On the $n$-cube take $2sn+3$ binary
labels, opposite at antipodes, changing in at most $2s+1$ positions
across every edge. Let $r$ be the first distance at which their
Hamming distance exceeds $2s$ times the input distance by at least
three. Uniformly in $s$,
$$
                      \boxed{r^3\ll n^2\log(2n).}                 \tag{1}
$$
The same conclusion holds on the middle layer $J(2n,n)$ with
exchange distance, by restricting to any matching cube. In
particular it holds for every [actual marked extension](Opposite-Slices.md#two-distances)
at demand $1+e(C)$.

The difficulty in using one noise rate is that, conditional on a
rare exception at one end, the other end might predict which axes
moved. Use a random face through the first endpoint and resample
**within the exceptional set** on that face. The mask of free axes
is independent of each endpoint separately.

## Resampling lemma

Let each corner $x$ of a binary cube mark at most $L$ axes. Let
$A$ have uniform measure $a>0$. For $0<\theta<1$ take a random
mask $I$, including each axis independently with probability
$\theta$. In the ordinary trial take $X$ uniform on the cube and
resample $Y$ uniformly on the face $F$ with the coordinates of $X$
fixed off $I$. In the restricted trial take $X$ uniform on $A$,
still independently of $I$, and take $Y$ uniform on $A\cap F$.

* In the restricted trial $Y$ too is uniform on $A$ independently
  of $I$. The probability that $I$ hits a mark at either endpoint
  is at most $2L\theta$.
* An event of probability $u$ in the ordinary trial has restricted
  probability at most
  $$
                        \eta+\frac{u}{\eta a^2}                 \tag{2}
  $$
  for every $\eta>0$. The event may depend on the whole mask.

Indeed for fixed $I$, both restricted endpoints are independent
uniform choices in $A\cap F$ conditional on $F$, whose selection
probability is proportional to $|A\cap F|$. This gives the first
assertion. Write $a_F=|A\cap F|/|F|$. Relative to the ordinary
trial the face has density $a_F/a$, so the restricted probability
of $a_F<\eta a$ is at most $\eta$. On all other faces the likelihood
ratio for the joint trial is at most
$(a_F/a)/a_F^2\le1/(\eta a^2)$, proving (2).

## A single mask size in expectation

Use the [uniform assignment and truncation](Rare-Error-Entropy.md#classes-of-small-diameter).
Write $T(x)$ for the errors among retained names, and $K$ for a
bound on both their number and the number of short axes, with
$n/r\le K\ll n/r$. Put $h=r^2/(4n)$. It will suffice to rule out
$$
                     h\ge C K\log(2n)                           \tag{3}
$$
for large $n$ and sufficiently large absolute $C$. Indeed failure
of (3) gives $r^2\ll (n^2/r)\log(2n)$, as claimed.

A rare name occurs in $T$ with probability at most $e^{-h/4}$.
Let $A$ be the event that $T$ contains other than exactly one
rare name. We show $a=\Pr(A)<n^{-3}$. Suppose instead $a\ge n^{-3}$.
Mark all short axes and all owners of errors in $T(x)$ at $x$.
Use the resampling lemma with $L=2K$ and $\theta=1/(16K)$.

In the ordinary trial the bit flip probability is $p=\theta/2$,
independently across bits. By (3) we have $p\ge100\log(2n)/h$
for $C\ge3200$. By the [shared set lemma](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions),
the event
$$
                 X\in A,\qquad |T(X)\triangle T(Y)|\le2
$$
has ordinary probability $O(n^{-10})$. Thus its restricted
probability is at most $1/8+O(n^{-4})$ by (2) with $\eta=1/8$.

In the restricted trial $X$ always belongs to $A$. With probability
at least $1-1/4-1/16$ the mask misses all marks at both ends and
$|I|<r$, by the lemma and $\mathbb E|I|=n/(16K)\le r/16$.
On this event every moving list is full and correct at both ends.
These lists pay the entire baseline. Every error difference costs
one more change on a stationary list. The excess is at most two
since the distance is less than $r$. Thus
$|T(X)\triangle T(Y)|\le2$, contradicting the preceding upper
bound.

Finally label each vertex by its unique rare name, using a common
blank on $A$. By the [edge count](Rare-Error-Entropy.md#entropy-of-the-unique-rare-name)
its entropy in nats satisfies
$$
              (1-a)h/4\le H\le(\log 2)(3K+2na).
$$
Here the upper bound counts all edges touching blanks. On the
others, changing the name requires two changes unless the edge
axis is marked at an end. Since $a<n^{-3}$ this contradicts (3)
and completes the proof.
