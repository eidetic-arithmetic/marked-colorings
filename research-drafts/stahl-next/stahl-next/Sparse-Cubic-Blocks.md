# One cubic term per matching on six odd blocks

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Let an antipodal binary coloring of the $m$-sets of $2m$
points be given by a polynomial of degree at most three in
point indicators. Partition the points into six odd blocks.
Use matchings within the blocks, leaving one representative
per block. Assume that on **each** such matching cube there
is at most one nonzero cubic coefficient. Its position may
depend on the matching.

**There is a one-change geodesic to a complement.**

Write $T$ for the alternating trilinear form given on distinct
coordinate vectors by the cubic coefficients, with repetitions
giving zero. A pair $uv$ denotes the vector $e_u+e_v$.
The cubic coefficient on three disjoint pairs $i,j,k$ is
$T(i,j,k)$, since this sums the point coefficients over the
eight triples obtained by taking one point from each. This
test is independent of the representatives and of the
other selected points.

## An unused pair cannot occur

Suppose $T(i,j,k)=1$ for a matching triple within blocks.
**No within-block pair $p$ avoiding the six points of these
three pairs can occur in any nonzero matching triple.**

Otherwise delete the two points of $p$. On the remaining
blocks both $T$ and $T(p,\cdot,\cdot)$ have nonzero
evaluations on some matchings, possibly with different
profiles. The first uses $i,j,k$, and the second uses the
other two pairs of a triple containing $p$. By
[simultaneous selection of alternating forms](Common-Minors.md#the-simultaneous-selection-theorem)
one matching contains witnesses for both evaluations.
Adjoin $p$ and complete within blocks. This gives two different
nonzero cubic terms since one uses $p$ and the other avoids it,
contrary to the hypothesis.

## Refining the partition

If there is no nonzero triple we already have quadraticity on
the count sections, as checked below. Otherwise take a witness
$i=uv,j,k$ as above. Let $w$ be an unused point of the block
of $u,v$, available by odd size. Since
$$
                   T(uw,j,k)+T(vw,j,k)=1,
$$
one of the two terms vanishes. Name $u,v$ so that
$T(uw,j,k)=0$.

Make $uw,j,k$ three separate even blocks of size two. In the
block originally containing $u,v$, split off $v$ as a singleton,
leaving an even block, possibly empty. In each other block
keep the points left after removing the indicated pairs.
This gives **six odd blocks and at most four even blocks**.

Each allowed pair of the new partition is either one of
$uw,j,k$ or avoids the original six points altogether.
The unused-pair observation kills every cubic test involving
one of the latter pairs. The only test on the three former
pairs also vanishes by construction.

## From the tests to count sections

For completeness, on a product of fixed-count layers, vanishing
of the sums over all cubes of three disjoint within-block exchanges
implies degree at most two in point indicators. This follows by
the [ordered-pair basis argument](Four-Fixed-Points.md#an-independent-set-of-tests)
applied to a product. Here are details for arbitrary counts.

Within a block, complement that block's indicator variables
if necessary to make its count $k$ at most half its size $n$.
This substitution preserves degrees and the tests. Order the
points and, at a $k$-set, let $a$ be the largest number
of disjoint moves from selected points to earlier unselected
points. The number of sets with $a=j$, $0\le j\le k$, is
$$
                         \binom nj-\binom n{j-1}.
$$
Indeed read selected points as up-steps, the others as
down-steps. Greedy pairing gives maximum height $k-a$.
The number of walks reaching height $k-j$ is $\binom nj$
by reflecting the steps through the first visit, leaving
$j$ up-steps. Subtract the count for the next height.

At any vertex of the product with $\sum a\ge3$ use one
three-move test to determine its value from vertices with
smaller total sum of selected positions. Thus the solution
space has dimension at most the number of vertices with
$\sum a\le2$.

In each block take the monomials indexed by $j$-sets whose
$\ell$th point has position at least $2\ell$, $0\le j\le k$.
Their number at degree $j$ is the same binomial difference
by the reflection count for walks never above zero. Use all
products of total degree at most two. They pass the tests
and are independent. In any nontrivial relation take a term
of largest degree, breaking ties by smallest total sum of
positions. Match its points within blocks to distinct earlier
points outside the term, possible by the position inequalities.
Sum the relation over the cube on these pairs with any fixed
choices completing the block counts. Only monomials choosing
one point from each pair can contribute, and every other such
monomial has smaller position sum. This is impossible.

The dimension count proves the claim. Applied to our refined
partition, the third differences vanish because the coloring
is cubic and all the corresponding $T$ evaluations vanish.
The [four-even-block theorem](Four-Even-Blocks.md#the-theorem)
now gives the desired one-change geodesic.
