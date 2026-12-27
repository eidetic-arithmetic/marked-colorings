# The two-thirds power by centers on overlapping faces

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[Uniformly few errors](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem) ·
[The one-mask logarithmic bound](Restricted-Resampling.md#the-bound) ·
[Independent proof by four observations](Rare-Error-Walk.md#the-stopping-point-and-the-later-observations)

## First three units

Let $s\ge0$ be an integer and let $f$ consist of $2sn+3$ binary
labels on the $n$-cube, opposite at antipodes, with Hamming distance
at most $2s+1$ on every edge. Write $r$ for the least distance
of excess at least three above $2s$ times input distance. Then
$$
                              \boxed{r\ll n^{2/3}.}               \tag{1}
$$
The constant is absolute. Restriction to any matching cube gives
the same bound for the first such distance on $J(2n,n)$, hence
in [every actual marked extension](Opposite-Slices.md#two-distances)
regardless of the weights.

We use the full reading of the exceptional labels and error bits.
On a random face most vertices have no error owned by a free axis.
The readings there have diameter two. If the readings are spread
out, they have a unique center. Two facts do the work. An edge
count forces the center itself to be **attained**. Testing the union
of two masks on both faces makes that center **predictable
from one corner**. Attainment gives small classes for the prediction,
and predictability gives large noise stability.

## Readings and marked axes

Use the [uniform assignment and truncation](Rare-Error-Entropy.md#classes-of-small-diameter)
with $n/r\le K\ll n/r$. Thus there are disjoint lists of at most
$2s$ labels per axis, predicting its bit after individual reversals,
with at most $K$ short axes having fewer than $2s$ labels. Let
$H$ give the full reading of the remaining labels. Write $T(x)$
for the set of errors on the lists, of size at most $K$ at every
$x$. Write
$$
                       W(x)=(T(x),H(x))
$$
as a binary word. At $x$ mark the short axes and the owners of all
errors in $T(x)$. There are at most $2K$ marks.

If two vertices differ only on axes unmarked at **both** ends,
their excess is exactly the Hamming distance of their words.
Indeed the moving lists are full and correct, and on all other
lists a change is precisely an error difference. Thus on such
pairs of distance less than $r$ the words are within distance two,
and on such edges within one.

Each class of $W$ has diameter at most $n-r$. Equal words give
nonpositive excess, and complementing one endpoint changes excess
$E$ to $3-E$. We will also use this diameter bound on the original
class when we enlarge it by a small neighborhood.

## Why the center occurs

Consider a face $F$ with free mask $I$, of dimension less than
$r$ and with no short axis in $I$. Say a corner of $F$ is clean
if none of its marks belongs to $I$. Assume

* the mean number of marks in $I$ at a uniform corner of $F$ is
  at most $1/100$,
* no single word occurs on more than $1/100$ of the face.

At least $99/100$ of the face is clean. Its clean words have
diameter at most two, so they lie in a unique Hamming ball of
radius one. Indeed any family of diameter two with more than
four members has this property. Translate one member to zero.
The pairs must intersect, and each singleton belongs to every
pair. With at least two pairs they form a star or a triangle,
and a triangle allows no singleton. One pair permits just two
singletons. This proves existence, and distinct radius-one
balls have at most two points in common.

Write $c_F$ for the center. We claim some corner of $F$ has
word $c_F$. Assume it is absent. Take any edge from a clean
corner $x$ to $y$ with edge axis unmarked at $y$. Then
$d_H(W(x),W(y))\le1$. In particular $y$ has at most one
erroneous name owned in $I$. If there is such a name, take the
half-face agreeing with $y$ on its owner. Otherwise use the
whole face. Each clean vertex there has word within two of
$W(y)$, by the unmarked comparison. These clean vertices
include more than four distinct leaves of the star, since
their total mass on $F$ is at least $49/100$. Together with
$W(y)$ their words still have diameter two or less. By
uniqueness of the enclosing ball, $W(y)$ is in the star.
As the center is absent, distinct words in the star differ
by two. Hence $W(y)=W(x)$, making $y$ clean too.

Partition the clean corners by word. By the cube edge
isoperimetric inequality each part has at least $\log_2 100$
edges leaving it per vertex on average, counting edges in $F$.
But every such edge ends at a dirty vertex marking that axis,
by the preceding paragraph. The total number is at most
$|F|/100$, contradicting the clean fraction. This proves
attainment.

## Two masks through one vertex

Suppose along a sequence $r^3/n^2\to\infty$. Put $h=r^2/(4n)$,
so $h/K\to\infty$. For any partition of the cube with each part
of diameter at most $n-r/2$, the probability that an ordinary
noise pair with independent flip probability $0<p\le1/2$ lies
in one part is at most
$$
                       \exp(-p h/2).                            \tag{2}
$$
In fact each mass $m$ is at most $\exp(-h/2)$ by
[bounded differences](Rare-Error-Entropy.md#classes-of-small-diameter)
and the [Bonami–Beckner bound](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions)
for the pair in that part is $m^{1/(1-p)}\le m\exp(-ph/2)$.
Sum over the parts.

Let $X$ be uniform, and let $I,J$ be independent masks, also
independent of $X$, with independent inclusion probability
$$
                         \theta=10^{-6}/K.
$$
Write $F_I$ for the face through $X$ free on $I$, and likewise
for $J$. Call a face good if it meets the hypotheses of the
preceding section and has dimension at most $r/8$.

With probability at least $0.99$ for all sufficiently large
members of the sequence, **both** faces are good, and on **each**
face at least half the corners have no marks in $I\cup J$.
Here are the estimates.

* Each mask has expected size at most $10^{-6}r$. The expected
  mean number of marks in its own face is at most $2\cdot10^{-6}$.
  A short free axis would already give mean at least one.
* The sum of squared word frequencies on $F_I$ has expectation
  at most $\exp(-\theta h/4)=o(1)$ by (2) for $W$. Indeed,
  conditional on the mask and outside bits, $X$ and a fresh
  uniform corner of its face are independent uniform corners.
  Unconditionally they are a noise pair with $p=\theta/2$.
  The same bound holds for $J$.
* On $F_I$ the expected fraction having a mark in $I\cup J$ is
  at most $4\cdot10^{-6}$. To see this, conditional on **both
  masks** a uniformly resampled corner of $F_I$ is uniform
  on the entire cube after averaging over $X$. The same applies
  to $F_J$.

Markov's inequality and a union bound give the stated probability.
On that event take all the corners from the last test on both
faces. Their words together have diameter at most two, since
differing axes belong to $I\cup J$, unmarked at both ends,
and $|I\cup J|\le r/4$. Each face supplies more than four
distinct words. Uniqueness therefore gives
$$
                           c_{F_I}=c_{F_J}.                      \tag{3}
$$

## A prediction with small classes

For fixed $x$ write $q_x(c)$ for the probability over the random
mask that its face at $x$ is good with center $c$. Choose $D(x)$
maximizing $q_x(c)$ with ties settled in a fixed order. If every
probability is zero take $D(x)=W(x)$. Conditional on $X$, the
two masks are independent. Therefore (3) gives
$$
   0.99\le\mathbb E\sum_c q_X(c)^2
         \le\mathbb E\, q_X(D(X)).
$$
This is a deterministic prediction from the corner alone. Whenever
$q_x(D(x))>0$, some good face through $x$ contains a corner with
word $D(x)$, by attainment. Thus **every** $x$ lies within $r/8$
of the word class it predicts, also in the fallback case. Each
class of $D$ has diameter at most $n-r+2(r/8)\le n-r/2$.

Finally resample $Y$ uniformly on $F_I$ through $X$. The joint
law of $(Y,I)$ is the same as that of $(X,I)$, and they determine
the same face. With probability at least $1-2(0.01)$ the face
is good and both $D(X)$ and $D(Y)$ equal its center. But for
this noise pair (2) applied to $D$ makes this probability at most
$\exp(-\theta h/4)=o(1)$. This proves (1).
