# Only boundedly many errors at a typical grid vertex

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[The first grid estimate](Rare-Name-Grid.md#uniform-sublinearity-for-any-fixed-extra-count) ·
[Bounded descriptions for all diameters](Three-Lost-Units.md#a-bounded-description-for-diameter-four-and-larger-diameters) ·
[The typical assignment on a middle layer](Typical-Assignment.md#the-result)

## A stronger weight-independent bound

In the [weighted cube setting](Rare-Name-Grid.md#uniform-sublinearity-for-any-fixed-extra-count)
with first excess $\Delta$, and $b=\lfloor(\Delta-1)/2\rfloor$,
we have
$$
               \boxed{r\ll_\Delta n^{1-1/(2b)}\sqrt{\log(2n)}}
                         \qquad(\Delta\ge3).                    \tag{1}
$$
As before each edge has cost at most its weight plus one and
the labels are opposite at antipodes. The weights are arbitrary
nonnegative integers. The result applies on the middle layer
by taking a matching cube. At five and six extra labels the
power of $n$ drops to $3/4$. At three and four the
[earlier](Growing-Faces.md#the-bound) [results](Three-Diameter-Faces.md#four-extra-labels)
also save the square root of the logarithm.

## A typical assignment for arbitrary cubes

This part works without the edge hypothesis. Take $N=\sum w_i+\Delta$
labels on the $n$-cube opposite at antipodes. Write $E$ for
excess over the total moving weight. More generally take $t$ to
be the first distance with $E\ge D$, for fixed $D\ge\Delta\ge1$,
assuming it exists. All constants in this section may depend on
$D$. Write $h=t^2/n$ and assume $h\ge C\log(2n)$, increasing
$C$ as necessary. Then there is a signed assignment to axes
with the following properties.

* Retain at most $w_i$ names on each axis $i$. Total shortage
  and the length of the remaining list are $O(1)$.
* The set $T(x)$ of erroneous retained predictions has bounded
  size except on a fraction at most $\exp(-c h)$ of the cube.

### Tail at every fixed displacement

We first prove that uniformly over all fixed axis sets $I$,
$$
             \Pr_y(E(y^I,y)\le\Delta-2D+1)\le e^{-c h} .        \tag{2}
$$
Here $y^I$ flips just the axes in $I$. For $D=1$ no example
satisfies the hypothesis on $t$ since a path to a complement
must use positive excess. Otherwise, by subdivision and
complementation $|E|\ll n/t$ everywhere. Use the
[uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
temporarily. As in the first grid estimate, the error word
consists of retained errors and the readings of the remaining
names, and we mark the short axes and the owners of errors,
at most $O(n/t)$ axes. For fixed endpoint words and varying
moving set, the [excess formula](Deficit-Thresholds.md#one-word-per-occupied-fiber)
is nonincreasing as this set grows. Changing one word bit
can change excess by at most one.

Let the probability in (2) be $\alpha>0$. Fix the bits on
$I$ to keep conditional probability at least $\alpha$. Write
$B$ for this event on the remaining $m=n-|I|$ axes. By
complementation we have $E\ge\Delta-D+1$ above distance
$n-t$, so $m\ge t$. If $y,y'\in B$ have word distance at
most $D-1$, then
$$
             E(y^I,y')\le E(y^I,y)+D-1\le\Delta-D .
$$
Indeed the moving set still contains $I$. Thus $d_H(y,y')\le
m-t$ since $d_H(y^I,y')=|I|+d_H(y,y')$.

Project $B$ as in the [density principle](Projected-Deficits.md#a-general-density-principle),
deleting at most $t/4$ axes and keeping preimages avoiding the
deleted axes in their marks. Words above one projected vertex
have diameter at most $D-1$ since their distance equals excess.
Use the [bounded description](Three-Lost-Units.md#a-bounded-description-for-diameter-four-and-larger-diameters)
of this family. Equal identifiers force all cross distances
of words to be at most $D-1$, hence projected diameter at most
$m-t$ in each class. Rank and witness count are bounded and
unhit witnesses persist. The density principle now gives
$$
                     t\ll n/t+\sqrt{m\log(2/\alpha)} .
$$
This proves (2), increasing $C$ to absorb the first term.

### From the tail to the assignment

Complementing one argument and using $I^c$ in (2) gives the
other tail at $2D-1$. Since $|E|\ll n/t$ everywhere,
$$
                   \mathbb E_y |E(y^I,y)|\ll1
                      \qquad\text{for every }I.                \tag{3}
$$
We can therefore repeat the [swapping argument](Uniform-Owner-Errors.md#swapping-coordinates)
in mean. For independent uniform $x,y$ and independent fair
coordinate swaps yielding $z,z'$, each of the six pairs has a
uniform first endpoint independent of its moving set, by
simultaneous sign flips. The square of the Euclidean norm of
$f(x)+f(y)-f(z)-f(z')$ in sign notation thus has bounded mean
by cancellation of the weighted distances and (3).
The degree-at-least-two Fourier mass summed over the outputs
is bounded since its multiplier here is at least two.
By [rounding to signed axes](Uniform-Owner-Errors.md#assigning-the-labels)
the total expected number of errors is $O(1)$ for this
assignment. Testing (3) on the sets of positive and negative
discrepancies gives bounded sum of absolute discrepancies.
Retain at most $w_i$ labels per axis as claimed.

As in the [fixed-set argument](Typical-Assignment.md#holding-one-set-fixed)
let $m_i(x)$ count errors on the retained list of $i$ at fixed
$x$. Against independent uniform $y$, substituting predictions
there costs $O(1)$ in mean. The shortages and remaining names
also cost $O(1)$. Thus in sign notation
$$
       \|m(x)\|_2\ll\mathbb E_y\left|\sum_i m_i(x)x_i y_i\right|
                  \le O(1)+\mathbb E_y |E(x,y)| ,
$$
by Khintchine's inequality. By (2) and its other tail averaged
over uniform $I$, except on a fraction $O(n e^{-ch})$ of first
endpoints the conditional probability of either tail is at
most $1/n$. Hence $\sum m_i(x)\le\sum m_i(x)^2=O(1)$ outside
this exceptional set. Adjusting $c,C$ proves the assertion.

## Applying the grid with bounded marks

Return to $D=\Delta$, $t=r$, and suppose (1) fails with the
ratio tending to infinity. Then $h/\log(2n)\to\infty$. Call
vertices with $|T|\le M$ regular, taking a fixed $M\ge1$ also
bounding the length of the remaining list and the shortage
sum as above. Let $\lambda=\epsilon h$ for sufficiently small
fixed $\epsilon>0$. Use as rare names those with error probability
at most $e^{-\lambda}$ on the whole cube. Write $R$ for the
rare errors. We claim
$$
                  1\le |R|\le b
$$
outside a set of measure $\exp(-\Omega_\Delta(h))$.

There are at most $2M e^\lambda$ nonrare names for large $n$.
Indeed when computing the probability for a single name one
may discard irregular vertices at a cost below $e^{-\lambda}/2$.
At regular vertices with no rare errors there are consequently
at most $2^M(1+2M e^\lambda)^M$ full words, including the
remaining readings. Each has measure at most $e^{-h/2}$ by
[the diameter bound](Rare-Error-Entropy.md#classes-of-small-diameter).
This proves the lower estimate by choosing $M\epsilon<1/4$.

For the upper estimate suppose regular vertices with at least
$b+1$ rare errors have measure at least $e^{-\lambda/4}$.
Fix the set of marked axes and the bits on those axes, at a
cost of a polynomial factor since there are at most $2M$
marks. Keep a part of measure at least $e^{-\lambda/2}$.
Split rare names independently into red and blue with equal
probability. Within this part the expected relative proportions
of all-red and all-blue rare sets are each at least $2^{-M}$.
Each variance is at most the probability that two independent
members share a rare name, at most $M e^{-\lambda/2}$ by
conditioning on one member. Thus one coloring has both
proportions at least $2^{-M-1}$.

Any two subsets of the cube of measure at least $e^{-\lambda}$
come within distance less than $r$. In fact distance to the
first set has mean at most $\sqrt{n\lambda/2}$ by bounded
differences using its zero set, and the upper tail at $r$
is less than $e^{-\lambda}$ for small $\epsilon$. Apply this
to the red and blue parts. On the resulting pair no marked
axis moves and the rare sets are disjoint, so the excess
is at least $2b+2>\Delta-1$. This contradiction proves the
claim.

Finally take the [same random grid](Rare-Name-Grid.md#a-random-grid-inside-the-input-cube)
of dimension $b$ with
$L=\lceil C_\Delta n\log(2n)/\lambda\rceil$.
Now $L^b=o(n)$ by failure of (1). All grid vertices are
regular with between one and $b$ rare names with probability
$1-o(1)$. The chance of an edge hitting a mark at a regular
endpoint is in total $O_\Delta(L^b/n)=o(1)$. For controlling
opposite sides apply the noise estimate to occurrences of each
rare name **at regular vertices**, so the sum of probabilities
is at most $M$. Thus the probability of a shared name on any
opposite sides is $O_b((L+1)^{2b}(n+1)M e^{-L\lambda/n})=o(1)$
for sufficiently large $C_\Delta$. The
[grid lemma](Rare-Name-Grid.md#a-grid-lemma) gives the
contradiction proving (1).
