# A single active layer suffices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Assume the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy)
on a proper partial three-coloring of five-sets on twelve points.
Split the ground into $U,K$ of sizes $2m+1,2b+1$ with
$m+b=5$ and $1\le m,b\le4$. Suppose there is **one** $m$-set
$X$ in $U$ such that

1. $X\cup P$ is active for every $b$-set $P$ in $K$. Its
   exterior class of color $k$ is exactly $K-P$.
2. For each $z\in X$ and every $(b+1)$-set $Q$ in $K$,
   $(X-z)\cup Q$ has color $k$.

**Then at least 90 sites are missed.** There is no requirement
of a crossing or any second active layer. No condition on
inactive misses or six-set coverage is used. By
[adjacency](Partial-Lists.md#moving-a-representative) the two
other exterior colors on $U-X$ are fixed as $P$ varies.

For example this applies to a full factor of a swap component
on a block of size $2b+1$ with $b$ chosen points, provided
no deletion outside that block can be replaced by its color
to give a miss. It applies also to the
[balanced color at one crossing](One-Balanced-Color.md#the-fixed-layer).
That proof uses the three-and-two part of the array
calculation through the opposite-class lemma.

## Forcing rectangles at one active layer

We show the implication from the
[opposite-class lemma](Layer-Opposite.md#the-lemma) to the
theorem separately for each size of the two ordinary classes.
This lets its proof use this implication for classes $3,2$
before dealing with $4,1$. Work by contradiction, assuming
at most 89 misses.

Consider sites $W\cup P$, $|W|=m$, $|P|=b$ in the same
layer. If no such site has color $k$, the
[odd-split theorem](Odd-Split.md#a-sharp-loss-on-a-single-layer)
applies. Otherwise the
[single-side test](One-Balanced-Color.md#a-site-of-color-k-on-the-layer)
gives $2\le |X\cap W|\le m-2$, so $m=4$ and $K$ is a triple.
Split $U-X$ into its two exterior classes $I,J$ of sizes
$a,5-a$, with $a=3$ or $4$ after naming them. The two points
of $W-X$ lie in one class.

In the array $X\times(U-X)$ take the union $E$ of the rectangles
$$
                    (X-W)\times(W-X)
$$
over every $W$ occurring at a site of color $k$ on this layer.
For each cell $(z,y)\in E$ and every $v$ in the class opposite
to $y$, the two four-sets
$$
            X-z+y,\qquad (U\setminus(X\cup\{y,v\}))+z          \tag{1}
$$
have all three extensions by $K$ inactive. This is precisely
[the four-pair argument](One-Balanced-Color.md#four-opposite-pairs-of-misses).
That argument uses only $X$, the two properties in this
theorem and the conclusion of the opposite-class lemma.
In particular the second active condition makes every
nonempty row of $E$ lie in one class.

Let $H$ consist of $X$ and the four-sets in (1). For a row
$E_z$ write $c_z$ for the size of its opposite class, arbitrary
at empty rows. Then
$$
                       |H|=1+\sum_z |E_z|(1+c_z).
$$
Indeed the first sides in (1) have three points of $X$ and
determine their cells. Each second side has one point of $X$,
specifying the row and thus its class, so both $y,v$ are
determined as well. If $|H|\ge30$ we are done.

## The remaining arrays

Take $L$ to consist of the four-sets $W$ obtained from
**any** two-by-two rectangle contained in $E$, by removing
its two rows from $X$ and adding its columns. Thus $H$ and
$L$ are disjoint, and sites on the layer of color $k$ project
only to $L$.

Apply the [random embedding](Odd-Split.md#a-random-embedding)
from four-sets of $U$, choosing one point of $K$ for each,
then pulling back the two colors other than $k$.
It suffices to prove 30 misses **outside $L$** in each such
partial two-coloring. Indeed those are original misses and
each site of the layer has selection probability $1/3$.

When $|L|\le2$, take any initial rectangle and fix $v$ in
the opposite class. Its four cells give four distinct
complementary pairs in $U-v$ missed on both sides. The
[weighted outer-pair inequality](Weighted-Outer.md#a-weighted-inequality-at-rank-four)
gives at least 32 uncolored four-sets, sufficient.

For the other arrays except two, use the following finite
test on just 126 sites. Require at most 29 misses outside $L$,
counting all of $H$ as missed. Require a proper partial
two-coloring of the four-sets of $U$. A site $X-z+y$ if
colored must use the class color of $y$ by property 1.
When row $z$ is nonempty and $y$ in the opposite class to
that row, the site **must** be colored, by (1) and the
second active condition. All these formulas are unsatisfiable.

The two exceptions are $a=4$ with $E$ either a three-by-four
or a four-by-three rectangle in $X\times I$. Both have
$|H|=25$. For these use the original twelve points and
the [partial coloring formula](aligned_triple.py) of the
[aligned triple check](Aligned-Triple.md#finite-check).
Set the inactive degree parameter to `None` and discard
every clause requiring a six-set to be nonblank. The remaining
conditions still hold on an actual coloring with the two
active conditions. In particular at active sites the relevant
palettes are nonempty by hypothesis. Set the sites above $X$
active with the specified exterior colors, impose property 2,
and require all sites above $H-\{X\}$ inactive. The upper
bound of 89 misses is impossible in both cases.

## Replay

The [generator](triple_block.py) uses four sorted row masks,
each empty or of size at least two in one class. It requires
every cell to belong to a rectangle, discards the empty
array and those already settled by $|H|\ge30$, and removes
duplicates by permutations within the two column classes
followed by sorting the rows. The following counts and
inferences were checked with CaDiCaL 2.1.2 and the independent
[ordered RUP checker](square_rup.cpp).

| Class sizes | Outer inequality | Nine-point formulas | Twelve-point formulas |
|---|---:|---:|---:|
| $3,2$ | 5 | 8 | 0 |
| $4,1$ | 5 | 46 | 2 |
| RUP inferences | | 182,551 | 41,394 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B triple_block.py --checker /tmp/square_rup
~~~
