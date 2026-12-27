# Covering missed edges by squares

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Keep the five-sets on twelve points that take at most one point
from each pair of a perfect matching. Take **any three intersecting
families** on these sites. Suppose every site missed by all three
is among $h$ specified sites or contains one of $q$ specified
four-sets. Then
$$
                         h+2q\ge10 .
$$
Equality is possible by the [ten individual losses](hexagon.md#minimizing-at-alternate-vertices).
In particular outside one four-set at least eight sites are
missed, and outside two at least six.

On **all** five-sets of twelve points this gives
$$
                         h+4q\ge42 .
$$
Indeed choose a uniform perfect matching. Each individual site
survives with probability $8/33$ and each four-set with probability
$16/33$. A killed four-set has no surviving extensions. Average
the first inequality and round up.

This concerns ordinary demand. With [arbitrary marks](ten-losses.md#theorem)
ten is also sharp for individual incidences. A whole square can
then be charged at four in the [mixed bounds](ten-losses.md#ignoring-a-pair-or-triple).

## The two ends of a square

Use the [six-cube](hexagon.md#complementary-palettes). At each
vertex collect the names of its incident edges and complete the
palettes at opposite vertices to complementary subsets of three
names. A missed edge has disjoint endpoint palettes after we pay
all available edges. The four surviving extensions of a retained
four-set are exactly the four edges of a square face. We may thus
cover missed edges by individual edges at cost one each and squares
at cost two each.

Suppose the total cost is at most nine. **At most one vertex has
empty palette.** Two such vertices require all their incident edges
to be covered. If adjacent, omit the edge between them. Each square
covers at most two of the other ten. At distance two there are twelve
edges and just one square containing both vertices. Use it at most
once, saving at most two over individual edges. At greater distance
no square can touch both. All three cases cost at least ten.

Choose the parity so every odd vertex has a nonempty proper
palette. Opposite vertices have the same parity. Among the sixteen
antipodal pairs of even vertices, an individual edge touches one
and a square touches two. Hence some pair is untouched. Move it to
the empty set and its complement by symmetric difference. Take
the end with a two-name palette as the empty set, and label its
palette 1 in the cyclic order
$$
       \{1\},\{1,2\},\{2\},\{2,3\},\{3\},\{3,1\}
$$
indexed from zero. Opposite labels differ by three. Since no
incident edge at either end is missed, its neighbors have labels
0, 1 or 2. Permute coordinates to sort them and exchange names
1 and 2 to make the number of zeros at most the number of twos.

## Charging each end separately

Place labels on the remaining odd vertices, one per antipodal
pair of triples. Consider an even vertex and its opposite. With
a given palette and its complement, let $a,b$ count losses at
the two vertices among edges to already labeled odd neighbors.
We can charge at least
$$
                  \lceil a/2\rceil+\lceil b/2\rceil
$$
to this pair. Indeed split each square's cost equally between the
two even vertices on its diagonal. It pays for at most two edges at
one end of our antipodal pair. Charge an individual edge to the
pair containing its even vertex. Minimize this bound independently
at every pair over **all eight** palettes, including empty and full.
The sum cannot decrease when more odd labels are specified.

Run `leancap-run bash replay-square-cover.sh`. The [checker](square_cover.cpp)
records neighbors as six counts in base eight. Keep prefixes with
sum below ten. In order of increasing number of triples placed, the
counts are
$$
 16,\ 96,\ 576,\ 3456,\ 18644,\ 84966,\ 299688,\ 714976,\
 971639,\ 596283,\ 326448 .
$$

## Choosing whole squares

For each complete odd labeling, couple the two ends of every
square. Represent the even antipodal pairs by the empty set and
the fifteen pairs of coordinates. For two different representatives
$v,w$, either $v,w$ or $v,\bar w$ differ in two bits. These bits
give the directions of the square. There are exactly two choices,
exchanged by taking antipodes. At $w$ use the opposite end from
the one used at $v$ precisely when the original distance was four.

Starting with no squares, mark all edges of chosen squares free.
At each even antipodal pair compute both the minimum remaining
$a+b$ and the minimum rounded bound above, omitting the free
edges. A settled pair accepts no more squares, so charge it the
first price. Charge the others the second, and add twice the number
of squares chosen. Stop at ten.

Otherwise choose an unsettled pair with strictly different prices.
If none exists, individual edges suffice for the remaining cost,
which would be a counterexample. The assertion in `cover` checks
this never occurs. Either settle the chosen pair or try each
square through it with another unsettled pair. Skip a square if
one of its two ends has both edges free. Two individual edges
replace that square at no extra cost. In particular the search
retains a cover with the fewest squares if any cover fits. No
fifth square could be bought.

The numbers of calls at zero through four squares, including
branches settling a pair, are
$$
               691934,\ 11038210,\ 4597295,\ 61470,\ 0 .
$$
This proves the matching bound.
