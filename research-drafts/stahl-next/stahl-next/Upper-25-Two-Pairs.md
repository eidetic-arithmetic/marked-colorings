# Intersecting the palettes over all deletions of a block

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $n\ge13$ points in the [one-mark setting](Upper-25-Alternating.md#theorem)
with disjoint blocks, the price remains at least $n-7$ in each
of the following cases.

* One ordinary pair, any number of other ordinary blocks of
  size at least three and marked traces of size at least two.
* Two ordinary pairs, any number of other ordinary blocks of
  size at least four and marked traces of size at least three.

## Deletion palettes

Use $v,N,b,f,P(T)$ and the relevant faces of the
[seven-point proof](Upper-25-Alternating.md#only-the-last-alternating-length-matters).
Start the order with the ordinary pair or pairs, then list all
other blocks, always consecutively. Suppose $b=n-8$ names suffice.

For a set $S$ of ordinary points write $\mathcal R(S)$ for all
sets obtained from $S$ by removing one point from every ordinary
block contained in $S$. Use
$$
                     L(S)=\bigcap_{T\in\mathcal R(S)}P(T).
$$
These palettes contain $P(S)$ and still decrease under inclusion
of $S$. In fact any reduction of a smaller set extends to a reduction
of a larger one containing it. At any newly completed block drop
a point outside the smaller set.

Use permitted positive names $L(B)$ and negative names $L(A)$
on the dual cell of $(A,B)$. Choose one distinguished point in
each ordinary block. On each side with an allowed site choose
a site depending only on this side, omitting the distinguished
points from all ordinary blocks fully contained there. This leaves
at least five points by the definition of allowed. As before,
whenever some side has a site, label equivariantly and take the
subdivided image chain. In a nondegenerate flag with all positive
labels, every step after the first grows the positive side. A
negative step would repeat the same label.

## Sites needed on a relevant face

Consider a relevant face with neither side containing an allowed
site. As in the [deficit count](Upper-25-Alternating.md#relevant-faces-without-an-allowed-site),
each side supplies at most four alternating letters. The two
losses from four sum to at most one. An ordinary block contained
in a side costs its size minus two, and a contained marked trace
costs its size minus one.

No side can contain two ordinary blocks. In the one-pair case
the only possibility is the pair and a triple. A side containing
both has at most three alternating letters, requiring a letter
of the first pair to reach three. But a word of length seven
starting in this side would need four. In the two-pair case the
only possibility is both pairs. They are consecutive at the
start so together give just one letter. At most two further
points lie on this side, giving the same contradiction.

Thus the two sides have sizes at most five. A five-set $A$ with
no allowed site contains one ordinary block $Q$ of size two or
three. It contains no marked trace. Indeed the only possible
exception would contain the first pair and a marked trace of
size two, also impossible by the starting-letter argument.
Consequently every $x\in Q$ gives
$$
                 L(A)\subseteq P(A-x),\qquad |P(A-x)|\le b-2 .
$$
For sizes $43,44$ at least one four-set contains no block.
Such a four-set has $|L|\le b-2$. These observations and the
[ordinary cone or sphere rule](Upper-25-Alternating.md#constructing-the-images)
settle sizes $43,44,53$, since $d=N-|A|-|B|\ge b-1$ in all of
them. We construct the remaining fillings in order $55,54$.
All choices are made compatibly with sign reversal.

## Two five-sets

Let $Q\subset A$ and $R\subset B$ be their ordinary blocks.
They are either two pairs or a pair and a triple. Write
$d=b-3$. Suppose $L(A)=L(B)=C$ of size $d$. If the boundary
were nonzero the [degree argument](rainbow-pairs.md#both-sides-full)
would force distinct names $c_t$ exhausting $C$ with
$$
              f(A-x+t)=f(B-y+t)=c_t
             \qquad(x\in Q,\ y\in R,\ t\notin A\cup B).
$$
Indeed all immediate enlargements have sites. All indicated
choices are allowed, since a second ordinary block in a six-set
would leave no site there. Their names are in $C$ and the degree
is unchanged for every choice.

Fix $y\in R$. Each $B-y+x$ for $x\in Q$ is allowed and misses
all $A-x+t$, so uses a name outside $C$. These names agree.
For $x\ne x'$ the site $v+(A-x-x'+y)$ needs two names. It
contains no forbidden set since $A$ had just the block $Q$,
and adding $y$ cannot complete a block in $A$. The site misses
all $B-y+t$ and both $B-y+x,B-y+x'$. Only three names lie
outside $C$, so the last two sites must agree. Their common name
over **all** $x$ is in every $P(A-x)$ and thus in $L(A)$.
This is a contradiction.

Also specify the filling when $L(A)=L(B)=C$ of size $d+1=b-2$.
Take the distinguished $x\in Q,y\in R$. The two disjoint sites
$B-y+x,A-x+y$ have distinct names in $C$, since
$P(A-x)=P(B-y)=C$. By our site choice the first name never
occurs positively on this boundary, and the second never occurs
negatively. Cone to the negative vertex of the first name. This
filling omits both the all-positive and all-negative facets of
$C$.

## Five and four

Let $A$ have size five with ordinary block $Q$, distinguished
point $x$, and $B$ size four. Suppose
$L(A)=L(B)=C$ of size $d=b-2$. Then $P(A-x)=C$. Check the
coefficient of the positive facet. A negative immediate enlargement
with a site starts with a negative label. One without a site has
positive palette $L(B+t)\subseteq C$. Equality gives zero contribution
by the preceding convention. So only flags growing entirely
positively need be considered.

Their sites omit $x$ and miss $B$. If $B$ contains no ordinary
block, they miss the allowed site $B+x$, whose name is in $C$.
Otherwise $B$ contains a pair $R$ and $Q$ too is a pair, since
this requires four alternating letters from $A$ and three from
$B$. Here there are no ordinary triples. Take the distinguished
$y\in R$. The [positive simplex](Upper-25-One-Column.md#the-positive-simplex)
applies directly. For each unused $t$ the site $B-y+x+t$ is
allowed, since it contains one point of each pair and just three
other points. Its name belongs to $P(A-x)=C$. On the simplex on
the unused points the face omitting $t$ avoids this name. Thus
the straight-line homotopy to the map using only singleton labels
preserves the top coefficient, staying in proper faces on the
boundary. A nonzero coefficient requires a bijection, with
$f(A-x+t)=f(B-y+x+t)$ for every unused $t$. But $v+(B-y+x)$
requires two names and misses every $A-x+t$, so must use both
names outside $C$. The allowed site $A-x+y$ misses it and every
$B-y+x+t$, leaving no name.

This proves the positive coefficient zero, hence the boundary
zero. All relevant faces now have the required fillings, contradicting
the alternating count.

## A single marked singleton trace

The same price holds if one marked trace has size one,
all other marked traces have size at least three and all
ordinary blocks have size at least four. Indeed in the original
[seven alternating points](Upper-25-Alternating.md#only-the-last-alternating-length-matters)
proof a relevant face without an allowed site cannot contain
any full block other than that singleton. Thus its sizes are
$44$ or $43$. At $44$ one side is good. At $43$ even a
four-set containing the singleton has $|P|\le b-1<d=b$, since
its extension by $v$ needs one name. This suffices for every
filling.

## A third block

With two ordinary pairs one more block may be shortened by one.
In other words, one ordinary triple or one marked trace of size
two is also allowed. Order the ordinary pairs first and second,
and place the shorter block third.

In the [relevance check](#sites-needed-on-a-relevant-face) a side
containing the first pair and the shorter block is excluded by
the same starting-letter argument, provided it misses the second
pair as a full block. A side containing the second pair and the
shorter block has the consecutive runs of these two blocks merged
into one, so contributes at most two alternating letters. Indeed
merging the runs costs an extra letter beyond the charge of
the shorter block. These arguments leave the
same list of sizes. No five-set contains an additional marked
trace.

The [two-five-set proof](#two-five-sets) is unchanged. For
[one five-set and one four-set](#five-and-four), only the case
of two pairs needs a check. The pair in $B$ must be the second
pair. Otherwise $B$ would need three letters including the
first letter of a seven-letter word. If the additional block
is a triple, $B-y+x+t$ could be forbidden only if the two other
points of $B$ were in that triple and $t$ were its last point.
But $t$ is unused, so all four letters in $B$ would occur in one
run. If the shorter block is a marked trace, $B-y+x$ cannot
contain that trace for the same reason. This justifies every
use of the positive simplex.

## Touching pairs

The price $n-7$ also holds for two ordinary pairs $xy,yz$ on a
path, with every other block disjoint from this path and from one
another, of size at least four for ordinary blocks and at least
three for marked traces. Count both discounts when appropriate.
Place $x,y,z$ first in that order, and use the
[original palettes](Upper-25-Alternating.md#only-the-last-alternating-length-matters).
A set containing a path edge can avoid both forbidden edges by
one deletion. Therefore the seven-point argument still bounds
each side without an allowed site by four alternating letters.
Neither a further full ordinary block nor a marked trace can occur
on such a side of a relevant face. Nor can it contain the whole
path, since the path would supply only one letter at the start
of the word and the side has size at most five.

Both path edges cannot occur across disjoint sides. The sizes
and palette bounds follow as in the seven-point proof. In the
$54$ degree argument suppose $A$ contains $x,y$, relabeling
the path ends if needed. If $z\in B$, use the positive choices
$A-x+t$ and the disjoint site $B+x$. Otherwise use $A-y+t$
and $B+y$. The chosen deletions prevent either path edge from
being completed for any unused $t$. An additional full ordinary
block in $A+t$ would leave no site there, which was excluded.
Thus the same argument proves the claim.
