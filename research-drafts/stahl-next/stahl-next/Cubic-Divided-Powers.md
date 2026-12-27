# A divided power detects unused pairs of a cubic

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The selection lemma

Let $T$ be an alternating trilinear form over $\mathbb F_2$ on
points, tested on vectors $e_u+e_v$ of pairs within given
blocks. Suppose any within-block matching has at most $t$
nonzero triples, and some matching has $t$ nonzero triples
**disjoint as sets of matching directions**. Keep the $3t$
pairs of these triples as a witness.

**No pair avoiding all $6t$ points of a witness occurs in
any nonzero matching triple.**

Indeed define $T^{[t]}$ on $3t$ vectors by summing, over
unordered partitions into triples, the product of the $t$
evaluations of $T$. This multilinear form is alternating.
On two equal arguments, terms with these arguments together
vanish. The others cancel in pairs by interchanging the
equal arguments between their triples. At the witness exactly
one product survives, by the upper bound $t$.

Suppose $p$ avoids the witness and occurs in a nonzero triple.
Off its two endpoints both $T^{[t]}$ and $T(p,\cdot,\cdot)$
then have nonzero matching evaluations. By
[simultaneous selection](Common-Minors.md#the-simultaneous-selection-theorem)
some matching contains witnesses for both forms. Adding $p$
gives at least $t+1$ nonzero terms, impossible.

## When the witness leaves room

Assume that in each block containing a witness pair there
are at least **two unused points**. Then there is a set $A$
containing one distinguished endpoint of each witness pair,
with the following description of **all** matching tests.

Replace the endpoints of the witness triples by their
distinguished endpoints to obtain $t$ disjoint triples of
points in $A$. On any three disjoint within-block pairs,
$T$ equals the parity of the number of these point triples
transversal to the pairs.

To prove this, call a pair bad if it occurs in no nonzero
triple. Badness with equality is an equivalence relation
inside each block. The [transposition proof](Common-Minors.md#the-simultaneous-selection-theorem)
applies to all profiles at once, since a bad pair has zero
evaluation in every profile. The unused points of each
block are all equivalent by the selection lemma.

For a witness pair $uv$, replace it by $uw$ or $vw$ using
an unused point $w$ of its block. One choice preserves its
triple by linearity, and all other witness triples remain
since they are disjoint. The discarded endpoint and a
second unused point are now unused together, hence equivalent.
Therefore exactly one endpoint of every witness pair lies
outside the class of the unused points. Use these outside
endpoints as $A$.

Pair each point of $A$ to its original partner. The tests on
such pairs have precisely the stated point-triple description.
This remains true for arbitrary distinct partners from the
unused-point class in each block, by the transposition
property. A test containing a pair entirely in that class
is zero. In any other test expand a pair of two distinguished
points as the sum of their pairs to one common auxiliary
point in the unused-point class. Choose these auxiliary
points distinct and outside the test. There are enough
because the class has at least as many points as the block
has distinguished points. Each term in the expansion is now
of the type already evaluated. This proves the description.

## Up to four disjoint cubic terms

Let the blocks be six odd blocks, and let $T$ come from a
cubic antipodal coloring as in the
[one-term theorem](Sparse-Cubic-Blocks.md#the-theorem).
Under the hypotheses above, if $1\le t\le4$ **there is a
one-change geodesic to a complement**.

For each distinguished triple containing two points of the
same block, split off two such points together as an even block.
They cannot contribute to a transversal on three pairs any
longer. For the triples meeting three different blocks, assign
each one a different block that it meets, when possible.
Split off its distinguished point there as a singleton,
leaving the rest of the block even. These operations give
six odd blocks and at most four extra even blocks, killing
every cubic test. Apply [the product degree test](Sparse-Cubic-Blocks.md#from-the-tests-to-count-sections)
and [the four-even-block theorem](Four-Even-Blocks.md#the-theorem).

By Hall's theorem the only exception is four triples all
meeting the same three blocks once each. Group the four
triples into two pairs of triples. For each group, pair
their points in each of the three blocks, splitting off
these point pairs as even blocks. For each group the two
point triples now contribute identically to any test and
hence cancel. This leaves six odd blocks and six extra
pairs, covered by [the six-pair theorem](Six-Even-Pairs.md#statement).
