# No cardinality limit on the paid list

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Free collision estimate

Consider the middle layer of $2n$ points with an arbitrary finite
binary palette at edge Hamming distance at most $2s+1$, where
$s\ge0$ is an integer. At each point designate $s$ labels compared
to signed indicators of that point. The designated lists are
pairwise disjoint. Let $Q$ be their mean total error and $F$ any
list of **other** labels, with no restriction on its size. Set
$$
          n^{-1}\le\rho=o(1),\qquad l=\log(1/\rho).
$$
Suppose $Q=O(\rho\sqrt n)$. Uniformly for
$\rho^{1/3}l^3\le\epsilon\le 1/2$, for all sufficiently large $n$
we have
$$
       \Pr_x\{D_F(x,-x)<\epsilon\sqrt n\}
           \ \ge\ c\frac{\epsilon^2}{l^2(\log l)^2}.             \tag{1}
$$
Here $x$ is uniform, $-x$ is its complement, and $c>0$ is absolute.
The starting dimension may depend on the sequence $\rho$
and the constant for $Q$.
No symmetry of the labels under complementation is needed.

In particular a polynomial saving in $Q/\sqrt n$ permits probing
complementary distances at a polynomially smaller scale than
$\sqrt n$. The absence of a size restriction lets us retain every paid label,
including all paid owners with tiny error, in the
[free-slice argument](Paid-Slices.md#only-the-endpoint-errors-enter).
As a result the exceptional probability in (3) of the
[complemented comparison](Complemented-Slots.md#sampling-and-expansion)
for $\rho=(\log n)^{-1/2}$ can be reduced from $O(\rho/\epsilon)$
to $O(n^{-1/8}/\epsilon)$
without changing its other free-square estimates.

## Assign a slot before sampling

Take
$$
 K=\lceil\log_2(\rho^{-2/3}l^2)\rceil,\qquad
 p=K\,\frac{\log l}{\epsilon\sqrt n},\qquad
 \Lambda=p\sqrt n\le C\rho^{-1/3}l^{-2}\log l .
$$
Independently assign each raw label of $F$ a uniformly random slot
in $[K]$. **Fix this allocation** for the cofill and mixed estimates.
Then independently include each raw label with probability $p$ in
its assigned slot, taking parity and applying the common independent
complement coin in each slot. There are no repeated labels. Samples
from disjoint sublists of slots remain independent given the allocation.
Single and distinct pair inclusion bounds are $p,p^2$.

In [the two-moment proof](Complemented-Slots.md#two-moments-of-the-cofill-error)
through (10) there, the estimates apply uniformly to every allocation.
Here the quantitative free-square inputs (4) continue to hold
with this more general $\rho$. The only additive term independent
of $Q$ in the incoming discrepancy estimate
$\mathbb E V^2=O((1+\lceil\sqrt n\rceil Q)/n)$ is $O(1/n)$,
which is at most $O(\rho)$. The good-edge cutoff is constant on
every active edge, so no $1/\sqrt n$ additive error enters the
first moment of the discarded readings. Furthermore
$l\le\log n$, $K=O(\log n)$ and $p=O(n^{-1/6})$, so the
exponential exceptions are negligible even in the large moments
of the potential. The clipped counts use $\lceil\sqrt n\rceil$ independently
of $|F|$. The exchange array and its exceptional estimates only involve
the labels changing on good exchanges, at most $n^2$ distinct labels
at a vertex. The hidden and simultaneous versions have the same
polynomial bounds. Even when a bad edge changes an arbitrarily large
number of raw labels it costs at most one for the probability of a
sampled change there. All uses of the count on that edge in the
sampling bounds permit clipping because $p\lceil\sqrt n\rceil\ge1$.
Thus no exceptional cost grows with $|F|$. This proves the same
$o(1)$ bound for the summed mixed errors and squares with sampled
bad changes as in [the summation](Complemented-Slots.md#summation-and-winding).
The constants above do not require averaging the allocation.

For the remaining terms, average the allocation as well. At a pair
with at least $\epsilon\sqrt n$ raw differences, each differing
label independently contributes zero to the vector of parity
differences with probability $1-p$, and each of the $K$ unit
vectors with probability $p/K$. We may first condition on inclusion
of any one or two specified distinct witnesses and on their assigned
slots, at a cost in probability $p$ or $p^2$ before conditioning on
slot locations. Their contribution just translates the resulting
vector. There are still $D\ge\epsilon\sqrt n-2$ independent
differing labels. Each character on $j$ slots has expectation
$(1-2pj/K)^D$ on this sum. By Fourier inversion, using $p<1/2$,
each point mass is bounded by
$$
     2^{-K}\sum_{j=0}^K\binom Kj \exp(-2pjD/K)
         =2^{-K}(1+\exp(-2pD/K))^K
         =O(2^{-K}).
$$
Indeed $\exp(-2pD/K)\le(1+o(1))l^{-2}$. Thus at most four
differing slots have conditional probability $O(K^4 2^{-K})$.

Write $\beta$ for the probability on the left of (1).
In the [elementary-step count](Power-Log-Range.md#the-elementary-steps)
the one and two label witnesses now have respective probability
bounds $pJ(x),p^2J(x)$ with
$J(x)=\mathbf1_{\{D_F(x,-x)<\epsilon\sqrt n\}}+C K^4 2^{-K}$.
The winding test therefore gives
$$
     1-\beta-o(1) \ \le\ C'\Lambda^2(\beta+K^4 2^{-K})+o(1).
$$
The second term inside parentheses contributes $o(1)$ after
multiplication, by the choice of $K$ and the upper bound on
$\Lambda$. This proves (1).

## Only the paid path remains

For $N=2ms+\Delta$ labels opposite at complements on $2m$
points, with $\Delta\ge 2\epsilon\sqrt m$, take now
$\rho=(\log n)^{-1/2}$ and choose the paid ground
of $2t$ points as in [the balancing argument](Paid-Slices.md#balancing-without-a-large-density-change).
Thus $t=O(m^{3/4})$, $n=m-t$, and all labels at free owners form
the designated lists. Take $F$ to consist of **all** $2ts+\Delta$
labels at paid owners. For $X=\alpha\cup z$ and
$Y=(P\setminus\alpha)\cup z$ with paid half $\alpha$ and free
half $z$, antipodality gives
$$
  D_F(X,Y^c)=|F|-D_F(X,Y)
        \ \ge\ 2ts+\Delta-D(X,Y)
        \ \ge\ \Delta-g .
$$
Here $g$ is the minimum cut cost along a shortest path on paid
halves and $\mathbb E g=O(\sqrt t)$ by
[the paid path bound](Paid-Slices.md#only-the-endpoint-errors-enter).
Choose a paid ground and half with both $Q=O(\rho\sqrt n)$ and
$\mathbb E_z g=O(\sqrt t)$ by the same density argument as there
and Markov's inequality. Thus the left side of (1) on this
slice is $O(n^{-1/8}/\epsilon)$. Only the path cost and the
**free** designated errors affect this argument. The remaining
$\Lambda^3\rho$ cost in the mixed estimates still limits the
price range.

## A bound from arbitrary accurate designations

More generally let $N$ antipodal labels on the $m$-sets of
$2m$ points have edge distance at most $2s+1$. Outside a set
of $b=o(m)$ points, suppose one can designate $s$ labels per
point as above with total mean error $Q_0=o(\sqrt m)$, measured
on the full layer. Put
$$
       r=\frac{\sqrt{b+1}+Q_0}{\sqrt m}.
$$
Then uniformly in these data
$$
       (N-2ms)_+=O\left(\sqrt m\,r^{1/3}\log^3(1/r)\right).     \tag{2}
$$
In particular **a polynomial saving** follows whenever
$b=O(m^{1-\delta})$ and $Q_0=O(m^{1/2-\delta})$ for some
$\delta>0$. The labels on the exceptional points need no
approximation at all.

Indeed take $t=b+1$ and sample a uniform paid ground of
$2t$ points containing the $b$ exceptions, and its uniform half.
The balancing proof only uses $b\le t$ and $n=m-t\sim m$ for
its bounded density. Keep the designations on the free ground
and put every remaining label into $F$. The preceding endpoint
argument gives a slice with $Q=O(Q_0)$ and mean paid path cost
$O(\sqrt{b+1})$. Apply (1) with $\rho=r$,
$l=\log(1/r)$ and $\epsilon=r^{1/3}l^3$. If the excess were
at least $2\epsilon\sqrt m$, the exceptional probability would be
$O(r/\epsilon)=o(\epsilon^2/(l^2(\log l)^2))$, a contradiction.

One may optimize (2) over the points retained for designation.
For instance, if disjoint lists are fixed at all but $b_0$
points, sort their total errors per point in decreasing order
$e_1\ge e_2\ge\cdots$. One can use
$$
      r=\frac{1}{\sqrt m}
            \min_{j\ge0}\left(\sqrt{b_0+j+1}+\sum_{i>j} e_i\right)
$$
whenever this tends to zero.
