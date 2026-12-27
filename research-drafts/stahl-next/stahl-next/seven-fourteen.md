# A seven-point obstruction at fourteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The local problem

Color the five-subsets of a thirteen-point set $U$, with disjoint sets
getting different names. Say a set sees the names on its five-subsets.
Suppose every nine points see at most four names.

**For every seven-set $A$, the sets taking at least three points
from $A$ use at least five names.** In particular every seven points
see at most three names. Indeed if $A$ itself saw four, every set in
question would lie with $A$ in some nine-set.

This is the local problem for one marked point $x$ at order fourteen.
A saving on demand $1+w\mathbf1_{x\in S}$ would use $5+w$ names.
Choose one name per ordinary five-set. Every nine ordinary points see
at most four, by the complementary demand. Conversely a coloring with
the nine-point bound and $b\ge5$ names gives a saving with $w=b-5$.
On every set through $x$ take all the names unseen by its complement.
Any two such sets meet at $x$.

The [incident-square theorem](square-cube.md#theorem) applied after
omitting any one ordinary point gives an eight-set seeing four names.
In fact each matching of the twelve remaining points supplies one,
the union of the ground sets at the four vertices of the square.
Thus the obstruction locates the first possible appearance of four
names exactly at eight points.

## A test by merging names

Fix any four names $C$, adjoining unused names if necessary. On
**every cyclic order of $U+x$** there must be two disjoint stable
ordinary sets with names outside $C$. Stable means that no two points
are consecutive. Otherwise merge all names outside $C$ on the stable
ordinary sets into one. Disjoint sets still have distinct names and
the nine-point bound persists. Color each remaining stable set
through $x$ with a name absent from its complement. This gives a
five-coloring of the stable graph at fourteen, contradicting
Schrijver's theorem.

In particular no six points see four names. Otherwise take those
four for $C$. Every set taking at least two points of the six has
its name in $C$. The other sets take at least four of the remaining
seven ordinary points and hence all intersect.

## Prescribing an outside triple

Suppose the conclusion fails for $A$, with four names $C$ covering
all sets taking at least three points of $A$. Write $H=U\setminus A$.
In a disjoint pair outside $C$ each set takes exactly three of the
six points of $H$, and the triples are complementary.

Fix **any** triple $X$ in $H$ and any two points $p,q$ of $A$.
Arrange seven consecutive positions as
$$
 p,\ X_1,\ Y_1,\ X_2,\ Y_2,\ X_3,\ q,
$$
where the $Y_i$ are two points of $H\setminus X$. Complete the
cyclic order arbitrarily. A disjoint stable pair outside $C$ must
alternate along the five middle positions, because it uses all of
$H$. One member is therefore $X$ with two points of $A$ avoiding
both $p,q$. Consequently every five points of $A$ with $X$ contain
a set named outside $C$. Every six points of $A$ with $X$ see at
most three names from $C$.

## Finite contradiction

Use points $0,\ldots,6$ for $A$ and $7,\ldots,12$ for $H$. Normalize
one disjoint pair outside $C$ to
$$
 \{0,1,7,8,9\},\qquad \{2,3,10,11,12\}.
$$
Keep the first name as 4 and collapse every other name outside $C$
to symbol 5. In particular the second set has symbol 5. Order the
names of $C$ from 0 to 3 by first appearance among the five-subsets
of $A$ in lexicographic order, unused names last. No two disjoint
sets can share any symbol except 5.

Run `python3 -B seven_fourteen.py`. The [checker](seven_fourteen.py)
validates 75672 inputs and 7919 additions ending with the empty clause,
using the [propagation format](local-thirteen.md#certificate-specification).
Glucose 4 generated the proof. Replay uses only Python's standard
library.

Rows are all subsets of sizes five through nine, in increasing size
then lexicographic order. Positive literal $6i+c+1$ means symbol $c$
in row $i$, counting from zero. Retain five-sets taking at most
three points of $H$. Their rows are singletons. Other five-set rows
are empty. Larger rows collect all symbols on retained subsets.
For rows containing $A$, include all of $C$ as well. This is harmless
even if some name was unused on $A$, since every five-set in such a
row takes at least three points of $A$. Also no retained five-set
is disjoint from $A$.

The inputs specify the fixed symbols and their order, single choices
and their allowed alphabets, containment of rows, and disjointness
between retained five-sets and complementary eight-sets for symbols
0 through 4. The bounds are three symbols on six points and four
on nine. For each triple $X$ of $H$ the preceding paragraph on
[cyclic orders](#prescribing-an-outside-triple) supplies the outside
choice on each five points of $A$ and the three-name bound within
$C$ on each six points of $A$.

## What remains for eight points

Let $D$ have size eight and see four names $C$. Every set meeting
$D$ at least four times has a name in $C$. On the five points outside
$D$ draw a pair if some extension by three points of $D$ has a name
outside $C$. Those three-point traces have empty common intersection,
by applying the theorem to $D-p$ for each $p$.

Deleting any one vertex of the pair graph must still leave a
cycle or a vertex of degree three. Otherwise the remaining graph
fits in a path on the other four vertices. Put them consecutively
in that path order. A stable set outside $C$ must now contain the
deleted vertex, since the path allows at most two points and its
edges exclude all the listed pairs. This contradicts the merging
test. Summing the five lower bounds of three gives at least five edges.
Equality would force every vertex to have degree two, giving a
five-cycle whose deletions are paths. Thus at least six edges occur.
