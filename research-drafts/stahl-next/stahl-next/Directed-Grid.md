# Filling a grid with a bounded correction on directed edges

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[The original grid lemma](Rare-Name-Grid.md#a-grid-lemma) ·
[The assignment](Typical-Grid.md#a-typical-assignment-for-arbitrary-cubes) ·
[The frozen axes](Frequent-Owners.md#a-bounded-list-of-exceptions-outside-a-small-set-of-axes)

## The directed grid lemma

Give each vertex $x$ of $\{0,\ldots,L\}^b$ a nonempty set
$S(x)$ from a finite pool and a real number $p(x)$. Orient each
edge in the increasing direction. Suppose
$$
 \begin{split}
   |S(x)\triangle S(y)|+p(y)-p(x)&\le 1\qquad (x\longrightarrow y),\\
                      |S(x)|+|p(x)|&\le M.
 \end{split}                                                   \tag{1}
$$
Assume $L,b\ge1$ and in every direction no name occurs on both
opposite sides. Then
$$
                              b\le 2M.                         \tag{2}
$$
In particular there is no need to count the edges on which
the symmetric difference exceeds one.

### Counting the names on one increasing path

Triangulate every unit box by increasing paths, one simplex
for each ordering of the coordinate increments. These are the
regions in which the fractional coordinates have a fixed
order, so the triangulations agree on common faces.

On each increasing path $x_0,\ldots,x_k$ put $S_j=S(x_j)$.
The total number of distinct names on this path satisfies
$$
 \begin{aligned}
   2\left|\bigcup_{j=0}^k S_j\right|
     &\le 2|S_0|+2\sum_{j=1}^k|S_j\setminus S_{j-1}|\\
     &=|S_0|+|S_k|+\sum_{j=1}^k|S_j\triangle S_{j-1}|\\
     &\le k+|S_0|+p(x_0)+|S_k|-p(x_k)\le k+2M .
 \end{aligned}                                                \tag{3}
$$
Only the first introduction of a name is needed in the first
line. Later appearances do not increase the union.

As in the [side argument](Rare-Name-Grid.md#a-grid-lemma),
assign each name a vertex of the unit $b$-cube, prescribing
each bit by the side on which that name occurs if any.
At each grid vertex choose any one of its names and use the
assigned vertex as its image. Interpolate affinely on the
simplices. Each side maps into the corresponding side, so
this map is onto. Indeed for any interior point $z$, the
difference of the map and $z$ has opposite strict signs in
each coordinate on the two corresponding sides. Apply the
Poincaré–Miranda theorem.

Thus some $b$-simplex has full-dimensional image, requiring
$b+1$ distinct chosen names along one increasing path of
length $b$. Equation (3) gives even $b\le 2M-2$, proving (2).

## Charging changes of mobile errors

In the [excess formula](Frequent-Owners.md#a-bounded-list-of-exceptions-outside-a-small-set-of-axes)
freeze a set of axes $K$ including all shortages. Use a grid
formed by flipping prefixes of disjoint ordered blocks outside
$K$ from a common start. Take $S$ to be any fixed projection
of the error bits owned in $K$ and the remaining readings $H$,
recording the ones. Let $D_i$ be the set of errors at owner
$i\notin K$. Write $\epsilon_i(x)=1$ until axis $i$ has been
flipped and $-1$ afterwards, using $1$ throughout if the
axis is unused. Put
$$
                     p(x)=\sum_{i\notin K}\epsilon_i(x)|D_i(x)|.
$$
On an increasing grid edge $x\longrightarrow y$ flipping $i$,
the edge hypothesis $E\le1$ gives
$$
 |S(x)\triangle S(y)|
 +\sum_{j\notin K,\ j\ne i}|D_j(x)\triangle D_j(y)|
 -|D_i(x)\triangle D_i(y)|\le 1.
$$
The increment of $p$ is bounded above by the last two terms,
since the term at $i$ changes by $-|D_i(x)|-|D_i(y)|$.
This is (1). In (2) one may therefore use any upper bound
$M$ on the combined number of selected ones and mobile errors.

In particular, if the static projection is nonempty almost
everywhere and every selected name is sufficiently rare, the
[random grid](Rare-Name-Grid.md#a-random-grid-inside-the-input-cube)
works with any fixed integer $b>2M$. More explicitly, suppose
the unfrozen face has dimension $m\sim n$ and put
$L=\lfloor m/(4b)\rfloor$. Measure probabilities within that
face. Assume the projection and size conditions hold outside
measure $o(n^{-b})$ and each selected name occurs on the good
set with probability at most $n^{-C}$, where $C>5b(2b+2)$.
Take a uniform start and the blocks from a uniform permutation.
Every grid vertex is good with probability $1-o(1)$ jointly.
For a prescribed opposite-side pair its inputs are uniform at
a fixed distance between $L$ and $bL$. Applying the
[noise estimate](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions)
to each occurrence on the good set and conditioning on the
modal distance bounds the probability of a shared name by
$(m+1)M n^{-C/(5b)}$ for large $n$. The union bound over
$O_b(n^{2b})$ pairs gives the impossible grid of (2).
