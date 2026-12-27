# Restoring many dense names by returning a few points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A necessary covering condition from the marked palettes

Let $m=n-3$, $p=m-2k+2$ with $k\ge4$ and $m\ge3k$.
Suppose $n-2k+1+W$ names suffice for demand $1+e(S)$,
with arbitrary nonnegative integer weights of total $W$
supported on three designated points. Consider the ordinary
sites, the $k$-sets missing the marks. For each name $c$
take any family $\mathcal F_c$ of ordinary sites using $c$.

Call a $3k$-set dense for $c$ when at least a fraction $\delta$
of its $k$-sets belong to $\mathcal F_c$, with $0<\delta\le1$.
Write $I_c$ for the intersection of all the dense sets for $c$,
taking the entire ordinary ground if there are none. Put
$L=\log(2e/\delta)$.

For **every choice of $p$ names** $C$ we have
$$
          \left|[m]\setminus\bigcup_{c\in C} I_c\right|
                  \le K\sqrt{km}\,L\log(2k)                    \tag{1}
$$
with an absolute constant $K$. The bound is useful, for example,
when $\delta$ is an inverse polynomial in $m$ and
$m/(k\log^4 m)$ tends to infinity. No total bound on the
number of ordinary names is needed.

The argument returns points to a random deletion until all
the designated names have witnesses. The
[probability that a dense name is lost](Three-Columns-Density.md#a-random-deletion-estimate)
can be too large to take a union bound over the names. Here
the **expected number of points one must return** has the
same quadratic dependence on the sampling rate.

## Returning points for one family

Let $\mathcal F$ be any family with at least one dense set,
and write $I$ for the intersection of its dense sets. In a
fixed subset $U$ disjoint from $I$, sample a set $Y$ by
independent choices with probability $q$. For $qL\log(2k)$
sufficiently small, we prove
$$
       \mathbb E\min_{S\in\mathcal F}|S\cap Y|
                        \le K_1 q^2 L^2\log^2(2k).              \tag{2}
$$
First, the probability that the minimum is positive is
$O(q^2L^2)$ by the
[two dense sets argument](Three-Columns-Density.md#simultaneously-protecting-names-on-anchored-sites).
Indeed choose a dense set $H$ and use its list of $O(L)$
exceptional points. Outside the event of sampling one of them,
failure costs $O(q^2L^2)$. For each exceptional point $x\in U$
a second dense set missing $x$ fails with probability $O(qL)$
independently of sampling $x$.

To control the cost beyond the first point, work on the
single set $H$. Let $f(T)$ indicate that some member of
$\mathcal F$ within $H$ misses $T\subseteq H$. Under uniform
$T$ the mean is at least $\delta/2$, since at least $k$
points remain with probability at least half and a random
$k$-subset of the remainder is uniform.

Process the points of $U\cap H$ in uniform random order,
revealing the sample as we go. We can reject some sampled
points. Maintain a product law on $T$ with all unprocessed
coordinates fair, including the coordinates outside $U$.
Write $h=\mathbb E f(T)$ under the current law and
$B=1+\log(1/h)$. Initially $B\le L$. For each unprocessed
point $i$ define $a_i$ by
$$
       \mathbb E[f\mid i\in T]=h(1-a_i),\qquad
       \mathbb E[f\mid i\notin T]=h(1+a_i).
$$
Then $0\le a_i\le1$ by monotonicity and
$\sum_i a_i^2\le 2B$. Indeed under the law conditioned on
$f=1$ the bias of the fair bit at $i$ is $a_i$. The relative
entropy is $\log(1/h)$, at least the sum of the marginal
relative entropies by subadditivity of entropy. Each of those
on a fair bit is at least $a_i^2/2$ by convexity.

If the next point $i$ has $a_i>1/2$, call it exceptional
at this step and reject it if sampled. For any accepted
sample point fix $i\in T$. At every other step, including
an exceptional one, give $i$ probability $(1/2-q)/(1-q)$
of membership in $T$. All other coordinates keep their laws.
Thus the multiplier of $h$ is $1-a_i$ on acceptance and
$1+qa_i/(1-q)$ otherwise. It is always positive. Hence some
member in $H$ avoids all accepted points, by positivity at
termination.

## Cost of rejections

Write $M$ for the number of exceptional steps. Conditional
on the order and all decisions at nonexceptional steps, the
number $Z$ of rejections is binomial with parameters $M,q$.
Indeed whether an exceptional point was sampled never affects
the procedure. We claim $\mathbb E M^2=O(L^2\log^2(2k))$.

For a specified next coordinate let $\Delta$ be the change
of $B$. For a nonexceptional step the multiplier has mean
one and lies in $[1/2,2]$ for small $q$. Taylor's estimate
for the negative logarithm gives
$$
          \mathbb E\Delta\le O(q a_i^2),\qquad
          \mathbb E\Delta^2\le O(q a_i^2).
$$
The same bounds hold at an exceptional step since $\Delta$
is nonpositive with magnitude $O(q a_i)$. With $r$ points
still to process, averaging over the next point therefore
bounds the conditional second moment of the next $B$ by
$(1+O(q/r))B^2$. Multiplication over the steps gives
$\mathbb E B^2=O(L^2)$ at every time.

The conditional probability of an exceptional step is at most
$8B/r$. Writing $M'$ for the count so far, the expected increase
of its square is at most
$$
       \frac8r\,\mathbb E[(2M'+1)B]
            \le O(L/r)\big(1+\sqrt{\mathbb E M^2}\big).
$$
Summing over the steps proves the claim on $M$.
The minimum in (2) is at most $Z$, so its expectation is
at most its probability of being positive plus
$\mathbb E\binom Z2=q^2\mathbb E\binom M2$. This proves (2).

## A common set of names

For any $b$ names with a common pool of $u$ points outside
their $I_c$, let $t\ge1$ satisfy
$$
             u\ge K_2\big(t+\sqrt{bt}\big)L\log(2k).
$$
For a sufficiently large absolute $K_2$ we can delete $t$
points in the pool and preserve all $b$ names. Indeed sample
there with $q=2t/u$. For every name choose a witness minimizing
its intersection with the sample. Return all sampled points in
these witnesses. By (2) the expected number returned is at most
$K_1 b q^2 L^2\log^2(2k)\le t/2$. The expected size remaining
is at least $3t/2$, proving the assertion.

Take $b=p$ and $t=2k-1$. If (1) fails for a large enough $K$,
there is a $(2k-1)$-set off which all $p$ names have witnesses.
In particular the same $p$ names occur off every consecutive
$(k-1)$-set of this set in cyclic order. The
[odd cycle of windows](Three-Columns-Density-Example.md#failure-of-the-marked-comparison)
is forbidden by the actual marked comparison.

## The restriction at a first failing order

Assume further that this is a first failing order for the
given rank and three weights, and $m\ge6k$. The conclusion
of (1), increasing $K$ by an absolute factor, holds for every
group of $m-6k+2$ names. Indeed use $b=m-6k+2$ and $t=6k-2$
in the same argument. All $b$ names having witnesses off the
remaining $t$ ordinary points would exclude them from every
site on these points and the marks. The remaining budget is
one below the price at the smaller order $t+3$.

## Nearly one distinct name per point

Here is a consequence at a first failing order. We can use
**all** occurrences of the names on ordinary sites, even if
we have enlarged their intersecting families, provided the
full marked demands are still realized. Fix any constant
$A\ge2$ and set $\delta=m^{-A}$. Apart from
$$
                        O_A(\sqrt{km}\log^2 m)                  \tag{3}
$$
points, each ordinary point $x$ can be assigned a distinct
name $c_x$ which is dense somewhere, but which has density
less than $m^{-A}$ on **every** $3k$ points avoiding $x$.

Indeed we may assume $m/(k\log^4 m)$ is sufficiently large
in terms of $A$, since otherwise the exceptional set can be
the whole ground. Put $b=m-6k+2$. Let $\ell$ be the number
of names dense somewhere. We first show
$$
                       b\le\ell\le m+O_A(k\log m).
$$
On any $3k$ points there are at most $p+1$ names, since they
avoid some $k-3$ ordinary points and the site on the latter
points with the three marks demands $W+1$. Hence a name
dense there always exists. Choosing one on each such set
is a proper coloring of the $3k$-sets, proving the lower bound.

For the upper bound sample all ordinary points independently
with probability $2k/m$. The first random deletion estimate
on one dense set per name bounds the loss probability for
each name by $O_A(k\log m/m)$. To avoid any error depending
only on $k$ in conditioning the sample size, condition on
its being at least $k-3$, an event of probability bounded below
by an absolute constant by the second moment bound above.
The conditional loss probability has the same bound, while at
most $p+1$ names survive. This proves the upper bound.

Greedily match disjoint pairs, each inside $I_c$ for a distinct
name dense somewhere. Stop when no further pair is possible.
There are at most $\ell-b$ pairs. Indeed put them consecutively
on a cycle and pick a dense name on each stable $3k$-set.
None of the assigned names is available on such a set, and
Schrijver's theorem requires $b$ other names.

Now take any $b$ unassigned names dense somewhere. Outside
the endpoints of the matching each of their $I_c$ has size
at most one. By the first-failure restriction their union
misses at most the number in (3) of points. Discard also
the $O_A(k\log m)$ endpoints. Each remaining covered point
can therefore be assigned a different one of the $b$ names
containing it in $I_c$. This proves the claim.
