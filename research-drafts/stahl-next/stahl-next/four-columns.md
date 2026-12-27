# Four weighted columns on a cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $U$ consist of ten ordinary points. Let $X$ consist of four
further points of nonnegative integer weights $w_i$, totaling $W$.
Give the five-sets of $U\cup X$ palettes of size at least
$1+e(S)$, where $e$ sums the weights on the site, with disjoint
palettes at disjoint sites. Fix a set $L$ of names leaving at
most $W+3$ other names. Call a trace $T\subseteq U$ active if
every name of $L$ occurs on a site disjoint from $T\cup X$.
One may also use witnesses with extra ground points outside
$U\cup X$, provided the same disjointness rule holds.

Give the five-sets of $U$ signs, opposite on complementary sets.
**Some six-set containing both signs has an inactive complement.**
Equivalently, join adjacent five-sets when the complement of
their union or the intersection of the two sets is inactive.
Some component contains complementary five-sets. Indeed the graph
is invariant under complementation, so otherwise give opposite
components opposite constant signs.

In particular, in any saving to $5+W$ at fourteen points with
four designated marks, **every choice of one ordinary name per
site has a rainbow Johnson triangle**. Thus some three pairwise
adjacent ordinary sites use three different names. This includes
the case of a common four-set as well as three sites in a six-set.

## Choosing five pairs

Suppose every six-set containing both signs has active complement.
Then $T$ is active whenever $U-T$ contains both signs. Indeed, take
a path inside $U-T$ between the two sites by single exchanges and
use the union at a change of sign.

A pair is bad if the eight points outside it have constant sign.
All these constants agree since any two such grounds share at
least six points. Bad pairs intersect, since disjoint pairs can
be put inside opposite five-sets. Thus they form part of a star
or a triangle. We can pair $U$ avoiding bad pairs unless the
entire star occurs. For a triangle match its points to three
outside points. For a star match the center first.

In the full star case all sites avoiding the center have the
same sign and all containing it have the other sign. Every
four-set avoiding the center is active. Keep eight points
avoiding it and pair them, pairing $X$ separately. Every five-set
taking at most one point per pair has ordinary trace inside an
active four-set, so must use only the $W+3$ remaining names.
This contradicts the [matching theorem](matching-cube.md#theorem).

Use a matching avoiding bad pairs. A vertex of the five-cube
chooses one endpoint per pair, so the signs at antipodes are
opposite. Write $T_e$ for the four common choices at an edge
$e$. If $e$ is split, meaning its ends have different signs,
then $T_e$ is active by the ends of $-e$.

## The rows and their repetitions

Take a set of $W+3$ names outside $L$, padding if necessary.
For each split edge $e$ let the row $P(e)$ have four columns
$P_i(e)$, each consisting of $w_i+1$ names on $T_e+i$. These
are outside $L$. We will use the following bounds.

* For an active pair $R$, each column $i$ uses at most $w_i+2$
  names over all rows with $T_e$ avoiding $R$. The palette on
  $R\cup(X-i)$ avoids $L$ and all these entries, proving the
  bound. In particular this applies to opposite rows by taking
  the omitted pair, and throughout any three-dimensional face
  with a split edge by taking the two opposite fixed choices.
* For an active triple $R$, columns $i,j$ together use at most
  $w_i+w_j+2$ names over rows with $T_e$ avoiding $R$. Use
  $R\cup(X-\{i,j\})$.

Call a name repeated if it occurs in at least two columns of a
row. Each row has one of the following patterns of repetitions.

1. One name occurs in all four columns.
2. One name occurs in three columns.
3. Two names occur twice, on disjoint pairs of columns.

In each case all other entries occur just once. To prove it take
opposite rows. A name common to them can occur only in one column
of each, the same column, by disjointness. By the first bound
there are $a\le4$ columns where the rows differ, by one entry
each way. After reserving their $W+4-a$ common names there are
at most $a-1$ left. Each row needs at least one and their choices
are disjoint. Thus $a=3$ or 4. For three, the three new entries
on each side agree. For four, either side uses at most two
different names for its four new entries. This gives the list.

Choose **any** repeated name $h(e)$ on each split edge.
In particular $h(e)\ne h(-e)$.

## At most two names on a three-dimensional face

For any two split edges $e,f$ in such a face there is an active
triple avoiding $T_e\cup T_f$. Their union has size at most six
since both contain the two fixed choices. Otherwise every seven-set
containing this union has constant sign. Those constants agree
by single exchanges among the additional points. The two ends
of $e$ are each in such a seven-set, a contradiction.

Consequently the bound for **two columns** applies to every
pair of rows. If two columns of one row are disjoint, their
total already reaches the bound. Thus in any other row every
new entry in one of those columns must come from the other.

* If a row has two repeated pairs, a column can gain only the
  common name of the two columns in the other pair. Hence all
  repetitions throughout the face come from those same two names.
* Otherwise suppose a row has a name $a$ repeated three times.
  Each of those three columns can gain only an entry of the
  fourth column. A different repeated name $b$ in any row
  occurs at least three times. It must occur at least twice
  among the three columns, so it must come from the fourth and
  be new in at least two of the three. The one-column bound
  throughout the face allows only one such $b$.
* If every row has a fourfold repetition, changing it to any
  different name requires a new entry in at least three of the
  four columns, again allowing only one alternative.

This proves the assertion for all choices of $h$.

## No exchange in a square

For split edges $e,f$ in a square, suppose their chosen names
are $a,b$ and the names on $-e,-f$ are $b,a$, respectively,
with $a\ne b$. Choose a pair $I$ of columns containing both
chosen names on their respective rows, with the complementary
pair $J$ containing both opposite chosen names on theirs. Each
of the four requirements forbids at most one of the six choices
since the indicated name is repeated.

Let $R,R'$ be the fixed triples of the square and its opposite.
Both are active. Use the two sites
$$
                        R\cup I,\qquad R'\cup J .
$$
The first avoids $a,b$ by the opposite rows on $J$, the second
by the original rows on $I$. The two sites are disjoint and
avoid $L$ by activity. They need $W+2$ names and have at most
$W+1$, a contradiction.

Now apply the [product of two graphs](active-cube.md#eight-facets-against-nine-squares)
with the names $h$ on split edges. The no-exchange property
permits the paths on squares. The two-name bound permits at most
one filling square per three-dimensional face. The eight facets
of a four-dimensional face cannot make a nonzero cycle, which
would need nine squares. The [parity contradiction](active-cube.md#the-parity-contradiction)
proves the theorem.

## Finding an odd cut of swaps

Suppose an ordinary choice at fourteen has no rainbow Johnson
triangle. Use the [tree drawing](winding.md#the-lift) of the
chosen names. At a five-set $A$ form the nonzero vector from
the lifted position of its complement to that of $A$. Along an
edge interpolate linearly. An edge through zero is singular.
As in the [swap proof](three-thirteen.md#a-chain-of-swaps-in-all-ranks),
a singular edge exchanges two names with their complements,
and a triangle containing one has exactly two such edges,
exchanging the same two names.

On nonsingular edges take the actual argument change of the
vector. On singular edges take $\pi$ when the first name
increases in a fixed order and $-\pi$ otherwise. These increments
sum to zero on triangles by the same triangle proof. By
[triangle reduction](winding.md#the-lift) they integrate to a
real argument $g(A)$. Then
$$
                 d(A)=(g(A^c)-g(A))/\pi
$$
is an odd integer and $d(A^c)=-d(A)$. On a nonsingular edge
$d$ is unchanged, and on a singular edge it changes by $\pm2$,
since complementation reverses our chosen increment there.

Equivalently, the sign $(-1)^{(d(A)-1)/2}$ is opposite at
complements and changes precisely on singular edges. On a path
to the complement an odd number of these changes exchange some
one pair of names $L$. Keep just the singular edges exchanging
that pair. Their number on each triangle is even, hence also
on every closed walk. Parity of their count from a root gives
signs changing precisely on these edges. They are opposite at
complements since the edge set is invariant under complementation
and the chosen path has odd count.

Any six-set with both signs contains an edge exchanging $L$,
so it sees both names. This contradicts the theorem with
$|L|=2$. The conclusion holds for any choice on the ordinary
sets, with no upper bound on the number of different ordinary
names beyond the palette size.
