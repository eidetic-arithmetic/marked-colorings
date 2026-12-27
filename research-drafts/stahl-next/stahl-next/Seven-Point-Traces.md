# Three colors when one family has intersecting traces on seven points

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The result

Partially color the five-sets of twelve points with three colors,
different on disjoint sets. Suppose that for some color there is a
set of at most seven points on which its traces are intersecting.
In other words this set hits the intersection of every two sites
in the color, allowing two equal sites.

**At least 90 sites are missed.** This is sharp. Give each color a
disjoint block, of sizes five, three and three, and use the color
on sites with a strict majority of its block, choosing any eligible
color when several qualify. The misses use two,
one and one points respectively, and the spare point.

The seven points and the color can be chosen together. There are
no hypotheses on the other two colors. In particular, if 89 misses
were possible, then **in each color every five-set would contain
an intersection of two sites of that color**. Take the complement
of that five-set to see this.

## A graph for an arbitrary two-color residual problem

For any collection $Q$ of $k$-sets, we seek the largest union of
two intersecting subfamilies, red and blue. Partition the ground
into parts so that permuting within each part preserves $Q$.
One can always use the classes under transpositions preserving
$Q$, since $(ab)$ and $(ac)$ generate $(bc)$ by conjugation.

Order each part, giving red the forward order and blue its reverse.
Within each part use [opposite shifts](Opposite-Shifts.md#opposite-shifts).
Every move stays in $Q$, preserves intersection in each family and
does not decrease the union. The two families may overlap. At
termination each is closed under moving a point earlier within its
part. For a site $x$ call the sites obtainable by these moves, including
$x$ itself, its descendants. Ancestors use the reverse relation.

Give each site of $Q$ two vertices, one per color. Join the two
copies of a site. Join two vertices of the same color if they have
disjoint descendants, one from each. Apply the latter test also to
a single vertex against itself and discard any vertex so forbidden.

**The maximum union equals the independence number of this graph.**
From a shifted pair of families select just one copy per covered
site. All descendants of a selected vertex were available in the same
family, so the selected vertices form an independent set. Conversely,
close an independent set under descendants within each color. This
creates no disjoint pair of the same color. These families cover at
least as many sites as the size of the independent set.

Both tests for building the graph use prefixes $P$ of the individual
parts in the order of the color.

* A site $y$ descends from $x$ exactly when
  $|y\cap P|\ge |x\cap P|$ for every $P$. The full parts give
  equality of the sizes there, as both sites have total size $k$.
  Within a part the inequalities are precisely componentwise
  comparison of the two sorted lists.
* Sites $x,y$ have disjoint descendants exactly when
  $|x\cap P|+|y\cap P|\le |P|$ for every $P$. Necessity follows
  by the first test. For sufficiency combine the lists of positions
  in each part, retaining repetitions and the source of each entry.
  In sorted order send entry $j$ to position $j$, starting at one.
  The inequalities ensure each entry moves weakly earlier, and the
  resulting sites are disjoint.

## Branching by whole families of shifts

Work in any induced subgraph on surviving vertices $S$, so all
the following deletions can be repeated. Fix a pivot $x\in S$,
and intersect its descendants $D$ and ancestors $U$ with $S$,
using only its own color. Both sets include $x$.

If an independent set meets $U$, it can be modified without loss
to include all of $D$. Indeed, every descendant of a member of $D$
is a descendant of the selected ancestor. Thus the whole of $D$
can be inserted with no same-color conflict, even between two
inserted vertices. Remove any opposite copies of inserted vertices.
At most one vertex is removed per new insertion.

Consequently branch either by deleting $U$, or by taking $D$
and deleting it and its neighbors. In the second case the
same-color neighbors are exactly the same-color neighbors of $x$,
since $x\in D$ and every child has a subset of those conflicts.
The other neighbors are precisely the surviving opposite copies
of $D$. These are the two branches of `possible` in the
[checker](support_seven.cpp).

The implementation precomputes the opposite copies of **all**
descendants, even those outside the current subgraph. Here
is why this gives the same deletion on the states reached.
For every surviving vertex, any absent descendant has its
opposite absent too. Initially a forbidden descendant would
forbid its ancestor. Deleting an ancestor set keeps this
invariant since it removes every ancestor of each deleted
vertex. When taking an independent set and removing its
neighbors, any taken vertex or opposite copy of a taken
vertex disappears along with its opposite. For any vertex
removed by a same-color conflict, every surviving ancestor
has the same conflict and is also removed. This applies to
the matching reduction below as well as the branch taking
the surviving descendants. Induction now justifies using
the precomputed deletion at every branch.

## Short matching certificates

A matching between two copies of $S$ uses pairs $(x,y)$ that
are edges of the induced graph. For a matching of size $m$, the
independence number is at most $|S|-m/2$. Every matched edge needs
a vertex outside an independent set and each such vertex can pay
twice, once in each copy.

Another certificate is an independent set $T\subseteq S$ and an
injection of all its neighbors in $S$ into $T$ along edges.
There is a maximum independent set containing $T$. Delete the
selected neighbors, then include all of $T$. Each deleted neighbor
has a distinct assigned vertex that was previously absent.

The checker looks for the first certificate by alternating paths.
If an augmentation fails, it tries the second certificate with
vertices reached on the starting side but not on the other side.
Only the certificates matter. The checker tests the matching edges
and distinctness explicitly before applying the bound. It checks
independence and that the entire neighborhood is matched into $T$
before taking $T$. It needs no optimality guarantee for the
matching algorithm.

## The seven-point enumeration

Extend the given set to seven points $A$. Take the traces of green
on $A$ and enlarge them to a maximal intersecting family of subsets
of $A$. This family is upward closed and contains exactly one member
of every complementary pair. Indeed, if a nonempty set is absent,
a member disjoint from it witnesses that its complement is present.
The full set is always present. We may give green **all** sites whose
trace belongs to this family, removing their other colors. This
can only increase coverage. The remaining sites form $Q$.

Thus we need only specify the winning traces of sizes one through
three. A winning singleton gives the star. Otherwise the winning
pairs are empty, a star with one to six edges, or a triangle.
Indeed two pairs meeting at one point either have a common center
with the whole family or a third pair joins their other endpoints,
forcing a triangle. For any such choice, include all triples
containing a winning pair and allow only triples meeting every
winning pair. Add any collection of the optional triples that
meet one another. Every such choice works. Small winning sets
meet one another and are closed upward through rank three,
so complementary completion introduces no disjoint pair.

For each pair pattern `enumerate` recursively appends optional
triples in increasing order of their bit masks, retaining for later
choices only triples meeting the new one. Required triples meet
all allowed triples. At every node test the current family unless
it is an image of one already tested under a permutation preserving
the winning pairs. The permutations act on the seven points only.
The number of distinct images seen is also checked against the
total number of nodes of this enumeration.

## Replay

From this directory, with GCC and assertions enabled, run

```sh
leancap-run g++ -std=c++17 -O3 -march=native support_seven.cpp -o /tmp/support_seven
leancap-run /tmp/support_seven
```

The target in each graph is an independent set of size
$|Q|-89$. Excluding it proves the result.

The full run returned the following counts. The first numeric
column counts triple lists for a fixed labeled pair pattern,
the second counts the representatives tested. The last two
columns count all calls to `possible` and the maximum on any
single representative.

| Winning pairs or singleton | Lists | Representatives | Calls | Largest |
|---|---:|---:|---:|---:|
| Singleton | 1 | 1 | 1 | 1 |
| Triangle | 1 | 1 | 7 | 7 |
| None | 1,278,686 | 604 | 675,728 | 3,617 |
| One | 6,212 | 82 | 98,364 | 3,405 |
| Two | 113 | 19 | 14,221 | 3,149 |
| Three-edge star | 9 | 5 | 2,039 | 1,271 |
| Four-edge star | 2 | 2 | 358 | 331 |
| Five-edge star | 1 | 1 | 35 | 35 |
| Six-edge star | 1 | 1 | 55 | 55 |
