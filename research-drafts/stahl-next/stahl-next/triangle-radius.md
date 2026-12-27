# A sharp distance for three kinds of classes

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Take $n\ge8$ and $n-7$ intersecting families of four-sets with no marks. Suppose each family either has a point belonging to all but at most three members, or takes only sets containing at least two points of some fixed triple. Then **at least 27 four-sets are missed**. Equality is possible at every $n\ge10$. On ten points take three disjoint triples and their three majority classes. The uncovered sets choose one from each triple and the remaining point. Add full stars at all extra points.

The first kind consists of families of diversity at most three, including stars and all Hilton–Milner families. The result also applies if each of the available families can be enlarged to one of the indicated kinds. The [checker](triangle_radius.py) uses only exact arithmetic.

## Proof

At eight points use complementary pairs. Remove a star and its center whenever possible, restricting the remaining families, which preserves the hypotheses. Thus we may assume no stars remain. If a counterexample remains, the [rank-four reduction](radius-core.md#residue-three) for nonstars gives $n\le19$, using only Hilton–Milner and pair prices. Thus there are at most twelve classes.

Write $j$ for the number of triangle classes and $H=n-7-j$ for the other classes. Designate a center for each of the latter. On the $m\ge7+j$ points outside all centers draw the edges contributed by the triples, each contributing at most three. Call this set of points the core. Each independent four-set in it can be covered only by one of the at most $3H$ exceptional members.

For $m\ge13$ or $m>7+j$ the core has at least $27+3(12-j)$ independent four-sets. For each edge budget $e=3j$ the routine **priced** finds a nonnegative rational $p$ with
$$I_4(G)+p(|E(G)|-e)\ge27+3(12-j).$$
It checks balanced unions of cliques by the [pair price lemma](five.md#single-demand-certificates), using four in place of five. The least slope required by rows above budget, clipped at zero, is tested on every row.

So $m=7+j\le12$, and all centers are distinct. If one triangle is only partially in the core the budget drops to $3j-2$. For $m=11,12$ the same price test works. At $m=9,10$ enumerate $j-1$ triangles and one pair, filling out shorter traces arbitrarily. This is done by deleting a private vertex of a triangle on one extra point. The bound still holds.

For a partial triangle at $m=8$, no edge gives 70 independent sets. A single edge gives 55. To leave fewer than 27 misses would require at least 29 core exceptions, spread over at least ten centers. At least nine of these centers lie outside the triangle. For each such center take a core exception in its class and an independent triple on the four complementary core points. This triple together with the center cannot belong to its class by disjointness. These nine distinct sets also require exceptions and avoid the triangle. But at most $33-29=4$ other exceptions remain.

### The matching argument

All triangles now lie in the core. Let $J$ consist of independent core triples having a disjoint independent core triple. The following two facts suffice.

* Every member of $J$ has at least three disjoint partners in $J$.
* There are 27 distinct independent core four-sets matched to 27 distinct members of $J$ by disjointness.

The routine **patterns** stores a vertex as the bit mask of its incident triangles. Add each triple by choosing zero to three old vertices and filling with new vertices, then sort the masks and minimize over permutations of the triangles. This loses no isomorphism type, including repeated triangles. Pad with isolated vertices. The numbers of patterns for zero through five triangles are 1, 1, 4, 16, 92 and 646. The routine **certify** checks the degree condition and constructs the matching by augmenting paths, explicitly testing distinctness and disjointness.

Count the 27 selected sets together with all sets formed by one center and a triple in $J$. In a centered class let $l\le3$ exceptions lie in this collection. Match each such four-set exception in the core to its predetermined partner. Each other exception consists of a different center and a triple in $J$. Greedily choose a disjoint partner in $J$ avoiding those already chosen in this class. There are at least three choices before exclusions.

Adjoin the class center to each chosen partner. This produces $l$ distinct sets in the collection that are disjoint from the corresponding exceptions and hence absent from this class. They cannot be regular members of another class because they contain only one center. Different classes produce distinct sets. Neither these sets nor the original 27 are covered by triangles. Thus if $L$ counts exceptions in the collection with multiplicity, at least $27+L$ distinct sets require one of those $L$ exceptions. This proves the bound.
