# Three common colors on eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Color the five-sets of eleven points $U$ so that disjoint sets have
different colors. Write $L(S)$ for the colors on the five-sets inside
$U\setminus S$. For three colors $C$, keep the triples and four-sets
$S$ with $C\subseteq L(S)$. Join two kept sets of different sizes
when disjoint.

If every eight points see at most three colors, some choice of $C$
gives a component containing **two disjoint four-sets**. In fact for
any such $C$ and any two disjoint kept four-sets, one of their
components contains such a pair.

To see existence of $C$ and the first two disjoint kept four-sets,
take complements in the [eleven-point alternative](local-thirteen.md#a-local-alternative-with-arbitrarily-many-colors).
For the stronger assertion relabel the two four-sets as
$A=0123$ and $A'=4567$, numbering the points from zero. If neither
component contains disjoint four-sets, the components are distinct.

Label the three colors $0,1,2$ by order of first appearance on the
five-sets avoiding $A$, ordered lexicographically. Collapse every
other color to one symbol 3, allowing disjoint sets to share that
symbol. Every eight-set still sees at most three symbols, as does every
Johnson ball. Indeed four symbols in a ball would have witnesses at
the center and three neighbors with union of size at most eight.

## Replay

Run `python3 -B local_thirteen.py` for existence, then
`python3 -B chain_eleven.py` for the stronger assertion.
The [checker](chain_eleven.py) verifies 22585 inputs and 2354
additions, ending in the empty clause under the assumption about
the two components. It uses the [same propagation format](local-thirteen.md#certificate-specification).

The first variables are $4r+c+1$ for row $r$ and symbol $c$, both
from zero. Rows are subsets of sizes five through nine in order,
then Johnson balls indexed by five-sets. Within each size use
lexicographic order on the increasing tuples. A variable says the
row sees that symbol. Require one symbol at each five-set, the
disjointness and order rules, the bounds on rows of size at most
eight and on balls, and the three colors on both complements.
Seeing a symbol propagates to supersets and from five- and six-sets
to balls whose center has union of size at most six with that set.
Every five-subset of such a union lies in the ball.

Next come two blocks, one for each component, indexed by the
four-sets then triples, again lexicographically. Require membership
of the two starting four-sets in their respective components.
Membership forces the three colors in the complement. It propagates
to any disjoint trace of opposite rank having the three colors
in its complement. Forbid membership in both components and
disjoint four-sets in one component. This completes the input rules.

## Consequence for three marks at fourteen

Suppose $5+W$ names supply $1+e(S)$ on five-sets of fourteen
points with all the weight on three designated points. Choose any
one name per five-set of the other eleven points $U$.
**Some eight ordinary points see four names.**

Indeed for a four-set $A$ of $U$ let $P_i(A)$ be the palette on
$A+i$ for each designated point $i$. For a triple $B$ let $K_i(B)$
be the complement in all $5+W$ names of the palette on $B$ with the
other two designated points. As in [the two-name argument](three-thirteen.md#equality-from-two-names),
on an edge of the graph for $C$ we have
$$
 P_i(A)\subseteq K_i(B)\setminus C,\qquad
 |P_i(A)|\ge e_i+1,\qquad |K_i(B)|\le e_i+4.
$$
Here $C$ is absent from $P_i(A)$ and present in $K_i(B)$, so the
inclusion is equality. All four-sets of a component have the same
three palettes. If two such sets are disjoint, extending them by
different designated points shows that those palettes are pairwise
disjoint. They need $W+3$ names but only $W+2$ are outside $C$.
This contradicts the theorem if every eight points see at most three.
