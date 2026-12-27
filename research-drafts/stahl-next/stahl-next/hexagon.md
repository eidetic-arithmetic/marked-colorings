# Ten missing edges on the cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Pair twelve points, and keep the 192 five-sets using at most one
point of each pair. The minimum number of these sets left uncovered
by three intersecting families is **ten**.

Consequently three intersecting families on all twelve points miss
at least $\lceil10\binom{12}5/192\rceil=42$ five-sets. Average over
a random perfect matching. The lower bound of ten also applies if
arbitrarily many other losses are confined to sets containing a
pair of a single matching. These statements concern unmarked demand.
For arbitrary marks see [five losses on every matching](five-losses.md#theorem).

For the stronger ordinary bound allowing all extensions of a
four-set at cost two, see [covering by squares](square-cover.md#theorem).

## Complementary palettes

Use the [six-dimensional cube](matching-cube.md#from-a-coloring-to-signs).
Each vertex chooses one point from every pair. An edge represents
the five choices fixed along it. Two represented sets are disjoint
exactly when one edge meets the antipode of the other.

Collect the names of incident edges at each vertex. Opposite
palettes are disjoint, so extend them to complementary subsets of
the three names. Give each edge the intersection of its endpoint
palettes. This keeps every color already used and each class is
still intersecting. Conversely any complementary palettes work.

We can avoid empty and full palettes without increasing the number
of missed edges. At an empty vertex put a singleton $i$ and at the
opposite vertex its complement. For each neighbor with palette $P$,
the gain at the empty vertex summed over the three choices of $i$
is $|P|$. The loss at the opposite vertex summed over those choices
is one if $P$ has size two and zero otherwise. Some choice therefore
works. Repeat for every empty vertex.

Order the six possible palettes cyclically as
$$
 \{1\},\{1,2\},\{2\},\{2,3\},\{3\},\{3,1\}.
$$
Their indices start at zero. Opposite cube vertices have labels
differing by three modulo six. An edge and its antipode together
cost
$$
            p(i,j)=\max(0,\operatorname{dist}_{C_6}(i,j)-1)
$$
missed sets. Indeed a missed set corresponds to empty intersection
or, on the opposite edge, full union. This proves an equivalent
minimum problem for maps from the cube to a hexagon.

## Minimizing at alternate vertices

Identify the cube with the subsets of $\{0,1,2,3,4,5\}$. Given
the labels at all odd vertices, the even vertices can be optimized
independently, one per antipodal pair. The minimum contribution at
one such representative with neighbor labels $i_1,\ldots,i_6$ is
$$
                 \min_j\sum_{a=1}^6 p(i_a,j).
$$
The sixteen representatives therefore count every antipodal pair
of edges once.

If the total were below ten, some representative would have zero
cost. Move it to the empty set by symmetric difference and its
label to 1 by rotation. Its neighbors have labels $0,1,2$. Up to
permuting coordinates and reflecting the hexagon, use $s$ zeros,
then $6-r-s$ ones, then $r$ twos, where $s\le r$. The only remaining
odd labels to specify are on the ten triples containing coordinate
0. Opposite triples are determined. Use the fifteen pairs as the
other even representatives.

Run `python3 -B hexagon.py`. The [calculation](hexagon.py) extends
these sixteen initial multisets one triple at a time. A triple
contributes its label at its three pairs and the opposite label
at the three pairs in its complement. At each pair use the minimum
sum over just the known neighbors, a lower bound on its final
cost. Stop when the sum of the fifteen lower bounds reaches ten.
The code stores six counts in base eight, which has room for all
six neighbors in a single digit. The numbers of prefixes below
the cutoff by depth are
$$
 16,96,576,3246,13704,39165,69632,42047,3527,357,0 .
$$
No complete labeling costs less than ten.

For equality give the empty set and singletons label 1. Give pairs
containing 0 label 1 and the other pairs label 2. Give triples
containing 0 label 0 and the others label 3. Extend by opposition.
Exactly the ten pairs avoiding 0 incur one loss each. The checker
also counts missed edges directly from the palettes.
