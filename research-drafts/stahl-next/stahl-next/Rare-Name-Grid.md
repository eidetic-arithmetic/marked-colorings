# Rare names on a cubical grid

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[The question at diameter four](Three-Diameter-Faces.md#the-next-diameter) ·
[Scores of error sets](Rare-Error-Walk.md#the-cost-of-a-set-of-errors) ·
[Growing faces without an edge bound](Ordered-Faces.md#any-number-of-extra-labels)

## Uniform sublinearity for any fixed extra count

Give the axes of the $n$-cube nonnegative integral weights $w_i$.
Take $\sum w_i+\Delta$ binary labels opposite at antipodes, with
at most $w_i+1$ changes along any edge in direction $i$. Let $r$
be the first distance at which label distance exceeds the total
moving weight by at least $\Delta$. For each fixed $\Delta\ge3$,
put $b=\lfloor(\Delta-1)/2\rfloor$. Then
$$
                 \boxed{r\ll_\Delta
                 (n^2\log(2n))^{b/(2b+1)}} .                \tag{1}
$$
In particular $r=o(n)$ **uniformly in all weights**. The bound
applies also on $J(2n,n)$ with integral point weights and the
analogous bound on an exchange. Restrict to a matching cube
and sum the weights in each pair.

For $\Delta=3,4$ the stronger [square root bound](Three-Diameter-Faces.md#four-extra-labels)
is available, using [growing faces](Growing-Faces.md#the-bound)
at three. At both five and six extra labels (1) gives
$O(n^{4/5}\log^{2/5}(2n))$. Here the threshold is the number of
extra labels. The [fifth unit with three extra labels](Deficit-Thresholds.md#fifth-unit-in-a-marked-extension)
is a different question. The edge hypothesis matters by the
[large weight examples](Ordered-Faces.md#why-the-number-of-labels-matters).

The main point is that an arbitrarily complicated walk through
singletons and pairs, changing just one bit per step, cannot
fill a grid square whose opposite sides have disjoint names.
In higher dimension one needs a count of faces in a cubical cycle.

## A grid lemma

Assign a nonempty set $R(v)$ of names from a finite pool to each
vertex of the subdivided box $\{0,\ldots,L\}^b$, with $L,b\ge1$.
Suppose

* adjacent sets have symmetric difference of size at most one,
* for each coordinate, no name occurs on both opposite sides.

Then some vertex has **at least $b+1$ names**.

Use cubical chains over $\mathbb F_2$. In the unit cube on
the pool, for $k\ge2$, a nonzero $(k-1)$-cycle has at least $2k$ faces,
with equality only for the boundary of one $k$-face. For $k=2$
this is the girth-four property and every four-cycle is a
square. For $k\ge3$ slice through a direction used by some
face. The crossing faces cut out a nonempty $(k-2)$-cycle
since the original boundary vanishes. There are at least
$2(k-1)$ of them. On each end the faces parallel to that end
have this slice as boundary, so at least one more face is
needed at each end. Equality makes the two end faces single
faces with the same projected boundary. Thus they are parallel
copies of the same face and the crossing faces are exactly the
extrusions of its boundary.

Send each vertex to its set as a Boolean vector, and each edge
to the joining edge or zero. Inductively the image of the
boundary of a $k$-cell, $k\ge2$, is a cycle of at most $2k$
faces. Send the cell to zero for zero boundary, and otherwise
to the single $k$-face just proved to exist. This is a chain
map. Every vertex of an image face is the image of an original
vertex of the cell, by induction on its boundary. The
[small check](rare_name_grid.py) enumerates all 4,395 maps
fixing zero into four bits in dimensions one through three.

If all the sets have size at most $b$, the map thus lands in
the subcomplex on subsets of sizes one through $b$, of dimension
$b-1$. This is impossible. Here are details for chains. For
each name choose a vertex of the unit $b$-cube, fixing its
$i$th bit to the side on which the name occurs if it occurs
on a side in direction $i$, using zero otherwise. Assign each
nonempty subset the vertex of its first name. Extend over the
target subcomplex by filling the boundary of each face inside
the smallest box face containing the assigned vertices, possible
by acyclicity. This preserves any side condition common to the
vertices. Composing, every side of the original grid maps into
the corresponding side of the unit $b$-cube. Every box face
therefore receives its fundamental chain from the sum of the
cells subdividing the corresponding grid face. Indeed this
holds at the vertices, and follows by taking boundaries and
using uniqueness in top dimension on each positive dimensional
face. At dimension $b$ the composite factors through zero, a
contradiction.

## Between one and half the short diameter

Suppose (1) fails along a sequence with fixed $\Delta$ and the
ratio tending to infinity. Let $d=\Delta-1$ and
$h=r^2/(4n)$. Write $E$ for the excess. By subdivision into
pieces shorter than $r$ and $E(x,-y)=\Delta-E(x,y)$, we have
$|E|=O_\Delta(n/r)$ everywhere. Apply the
[uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem).
Reorient labels, retain at most $w_i$ at axis $i$ and use the
word of retained errors $T(x)$ together with the readings $H(x)$
of the remaining labels. Mark each short axis and each owner
of a retained error. Choose an integer $K$ with
$n/r\le K\ll_\Delta n/r$ bounding the number of marks, $|T|$
and the length of $H$. When all moving axes are unmarked at
both ends, word distance is exactly $E$.

We have $h/K\gg_\Delta r^3/n^2\gg\log(2n)$ with the last
ratio tending to infinity, since $b\ge1$. Equal words imply
nonpositive excess, so each word class has diameter at most
$n-r$. By [bounded differences](Rare-Error-Entropy.md#classes-of-small-diameter)
its measure is at most $e^{-2h}$. Summing over the readings
of $H$ gives
$$
                      \Pr(T=S)\le e^{-h}                        \tag{2}
$$
for every fixed set $S$, for all sufficiently large $n$.

Call a name rare if its probability of occurring in $T$ is at
most $e^{-\lambda}$ where $\lambda=h/(4d)$. Write $R$ for
the rare part of $T$. We claim that except on a fraction smaller
than every inverse polynomial,
$$
                             1\le |R|\le b .                    \tag{3}
$$

Use [restricted resampling](Restricted-Resampling.md#resampling-lemma)
on either exceptional set $A$, of measure $\alpha>0$, with mask
probability $\theta=1/(32K)$. With probability at least $3/4$
the mask misses all marks of both endpoints and has size below
$r$, by the mark bound and $n\theta/r\le1/32$. Thus
$|T(X)\triangle T(Y)|\le d$ on this event. Any event holding
on these trials has probability at least $\alpha^2/8$ in the
ordinary trial, using the resampling lemma with $\eta=1/4$.
The ordinary pair is independent bit noise of rate $p=\theta/2$.
For any event of measure $\mu$ the probability of both ends
in it is [at most](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions)
$\mu^{1/(1-p)}\le\mu^{1+p}$.

* If $|R|>b$ at both ends, the two sets must share some rare
  name since $2b+2>d$. In the ordinary trial the probability
  of sharing any rare name is at most $K e^{-p\lambda}$ by
  summing the noise bound over the names.
* If $R$ is empty at both ends, both are in one class
  $A_S=\{x:R(x)=\varnothing,\ S\subseteq T(x),\ |T(x)-S|\le d\}$,
  using the intersection for $S$. At most
  $K e^\lambda$ names are nonrare. By (2), each class has
  measure at most $(1+Ke^\lambda)^d e^{-h}\le e^{-h/2}$.
  The multiplicity is at most $(1+K)^d$ by counting deletions.
  Summing the noise bound over these classes gives ordinary
  probability at most $(1+K)^d e^{-ph/2}$ of sharing a class.

Both bounds are smaller than every inverse polynomial because
$p\lambda/\log(2n)\to\infty$. This proves (3).

## A random grid inside the input cube

Take $L=\lceil C_\Delta n\log(2n)/\lambda\rceil$ for a sufficiently
large fixed $C_\Delta$. By the assumed failure of (1),
$$
          L^b\ll_\Delta \frac{n^{2b}\log^b(2n)}{r^{2b}}
                              =o(r).
$$
In particular $bL<n/2$ eventually. Take $b$ ordered disjoint
blocks of $L$ directions from a uniform random permutation.
From a uniform corner, independently chosen, flip the first
$v_i$ axes of block $i$ for each $i$. This gives the input
point at grid vertex $v\in\{0,\ldots,L\}^b$.

Every point is uniform independently of the permutation.
Thus (3) holds at every vertex with probability $1-o(1)$.
Each edge uses a uniform direction independent of either
endpoint separately. The probability of any edge hitting
a mark at either end is $O_b(L^b K/n)=o(1)$. Off these hits
adjacent rare sets have symmetric difference at most one.

For a fixed pair on opposite sides in some coordinate, the
input points are uniform at their prescribed distance $m$,
where $L\le m\le bL$. This is the ordinary noise pair at
rate $m/n$ conditional on making exactly $m$ flips. The
conditioning event has probability at least $1/(n+1)$
since $m$ is a mode. By the same noise estimate as above
the chance of sharing a rare name is at most
$$
                 (n+1)K\exp(-L\lambda/n).
$$
Even summing over all $(L+1)^{2b}$ pairs this tends to zero
for $C_\Delta>2b+4$. Some grid therefore satisfies both
hypotheses of the grid lemma, yet every vertex has at most
$b$ names. This contradiction proves (1).
