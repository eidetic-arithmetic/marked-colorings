# Two points in and two out

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Quadratic paths](Quadratic-Paths.md#a-path-for-each-possible-endpoint-parity) ·
[Six choices of two points](Reverse-Intervals.md#a-version-using-signs-alone)

## One balanced restriction suffices

Let $h$ be any antipodal two-coloring of the $m$-sets of $2m$
points, $m\ge3$. Choose **any** disjoint two-sets $R,B$. Let
$p=m-2$, let $M$ be the other $2p$ points and put
$$
                   f(T)=h(R\cup T),\quad T\in\binom Mp.
$$

**If $f$ is quadratic on matching cubes, $h$ has a one-change
geodesic to a complement.** There is no condition on the
other colors, beyond antipodality. In the marked problem this
gives the full price $W+2d+2$ on $KG(2m,m-1)$ at demand $d+e(S)$,
$1\le d\le m-1$, whenever the signs of a putative saving have
such a restriction, by the [path charge](Three-Spare-Paths.md#paths-with-three-changes).

In fact suppose that $h$ has no such geodesic. For every order
of $2p$ distinct points of $M$ on a circle, read $f$ on its
$2p$ consecutive windows of length $p$, including the windows
that cross the end of the list. Then

* every $p+1$ consecutive windows use both colors,
* there are **at least four** changes around the circle.

Indeed write $T_0,\ldots,T_{2p}=T_0$ for the windows, so
$T_{i+p}=M\setminus T_i$. The first $p$ steps give a geodesic
from $T_0$ to its complement. A monochromatic such path would
give a monochromatic path of length $m-2$ in the original
layer, [which suffices](Cut-Paths.md#relation-to-instability-in-consensus).
The same holds for every cyclic shift. If there are just two
changes on the circle there must therefore be one on each half.
But
$$
                 h(B\cup T_i)=1-f(T_{i+p}).
$$
This gives the same ordered exchanges with one change both
for $R$ and for $B$, contradicting the
[six-choice obstruction](Reverse-Intervals.md#a-version-using-signs-alone).

Now if $f$ ever agrees at complements, quadraticity gives a
monochromatic geodesic by [the endpoint theorem](Quadratic-Paths.md#a-path-for-each-possible-endpoint-parity).
Otherwise $f$ is antipodal. The same theorem gives a one-change
geodesic for $f$. Its departing points followed by its entering
points give a circle with just two changes, again impossible.

More generally, if the one-change question holds in dimension
$p$, a failure in dimension $p+2$ cannot have **any** antipodal
restriction of this form. This uses just the circle argument.

## An independent set of tests

Fix any total order on $M$. For $T\in\binom Mp$ let $a(T)$ be
the maximum number of disjoint pairs $i<j$ with $i\notin T$ and
$j\in T$. For each $T$ with $a(T)\ge3$ choose **any one** triple
of such pairs. Test that the sum of $f$ modulo two on the eight
sets obtained by independently making the three replacements
$j\to i$ is zero.

For $p\ge2$ these
$$
                 \binom{2p}p-\binom{2p}2                         \tag{1}
$$
tests are independent and sufficient for quadraticity on
matching cubes. In fact they characterize the restrictions
of polynomials of degree at most two in the point indicators.
Thus they use the fewest possible linear tests over $\mathbb F_2$
for this property. When $p=1$ the property is automatic.

For the count read the points in order, adding one on $T$ and
subtracting one elsewhere. Pair a member of $T$ to an unused
earlier nonmember whenever available. The number left unpaired
in $T$ is the maximum height of this walk. Indeed an unpaired
member occurs just when a new maximum is reached, and each
prefix forces at least as many unpaired members as its height.
Thus the maximum is $p-a(T)$. The number of walks reaching
$p-2$ is $\binom{2p}2$ by reflecting the remaining steps after
the first visit, giving walks ending at $2p-4$. These are exactly
the untested sets. Independence holds since the seven other
terms in each test have strictly smaller sum of point positions
than $T$.

It remains to exhibit $\binom{2p}2$ independent quadratic
functions passing the tests. Use the monomials
$\mathbf1_{S\subseteq T}$ indexed by sets $S$ of sizes $b=0,1,2$
whose $j$th smallest point has position at least $2j$. There
are $1,2p-1,\binom{2p}2-2p$ such sets respectively. Each passes
every test because at least one of the three exchanges misses
its variables. In a nontrivial relation take a largest degree
$b$ and then a term $S$ of that degree with smallest sum of
positions among the terms with nonzero coefficients. Match the
members of $S$ in order to distinct earlier points outside $S$,
possible by the position inequalities. Sum the relation on
the $b$-cube of these pairs with any fixed $p-b$ other points.
Only terms choosing one member of every pair can survive, and
any such term other than $S$ has smaller sum of positions.
This is impossible.

The dimensions now agree. In particular vanishing on these
tests implies quadraticity in the point indicators, hence on
every matching cube. The converse holds since each test cube
extends to a matching.

## How often a third difference is required

At a failure with $p\ge3$, every $R,B$ and every choice of the
tests above must give a nonzero third difference. For example
in dimension fourteen each pair of fixed two-sets requires a
failed test among $\binom{24}{12}-276$ independent tests.

For every order there is even a $T$ with $a(T)\ge3$ at which
**all** triples of eligible pairs fail. Otherwise one could
choose a passing test at every such $T$. By uniformly relabeling
a fixed system of tests, each of its cubes is uniformly distributed
over three disjoint exchanges with a fixed set of $p-3$ further
points, jointly sampled on $M$. Thus a uniformly sampled cube
in each restriction has nonzero third difference with probability
at least the reciprocal of (1).
