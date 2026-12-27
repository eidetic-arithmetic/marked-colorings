# A matching with a marked pair and a marked singleton

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On thirteen points take six disjoint pairs and a free point $v$.
Give unit marks to $v$ and **both** endpoints of one pair. Keep
only five-sets using at most one endpoint of each pair. Then
the price of one plus the number of marks on a site is **eight**.

The ordinary Kneser coloring and three stars give the upper bound.
Suppose seven names suffice. Use the [six-cube of choices](matching-cube.md#from-a-coloring-to-signs),
with the marked pair in direction zero. Call the two five-cubes
obtained by fixing its bit the layers. Edges correspond to sites
avoiding $v$. A within-layer edge needs two names and a crossing
edge needs one.

At each vertex collect the names on its incident edges. Opposite
vertex palettes are disjoint. A square fixes four choices.
The site comprising their opposites and $v$ misses every site
on an edge incident to any vertex of the square. It needs three
names within a layer and two if the square crosses between layers.
Consequently **a square sees at most four names within a layer
and at most five otherwise**.

## Four cases

The vertex palettes have sizes from two through four. We can
interchange the two layers, permute and flip the five other
directions, and freely rename colors. Use the following cases
in the [checker](upper25_three_columns.py).

* With four names at some vertex move it to zero. Its antipode
  has two or three names. Put these two disjoint palettes in
  consecutive intervals, the four names first.
* Otherwise every vertex palette has size at most three. If the
  union at a within-layer edge has size four, the two palettes
  are triples sharing two names, by the demand on that edge.
  Move the edge to $0,2$ and put the palettes at $\{0,1,2\}$
  and $\{1,2,3\}$.
* In the remaining case every within-layer edge sees at most
  three names in its two endpoint palettes. Indeed its required
  intersection has size at least two.

Order names by their first appearance in a specified order of
the vertex palettes. In the first two cases begin with the
specified two vertices in the indicated order. The normalizations
are compatible with this order by breaking ties within the first
palette.

## Replay

Run `leancap-run python3 -B upper25_three_columns.py` with
python-sat 1.9.dev27. Use seven membership bits per palette.
At each edge give a subset of the two vertex palettes by
componentwise implications, requiring its size to meet the
demand. At each square use a superset of its four vertex
palettes and impose the upper bound by excluding every subset
one larger. Use the same rule for any additional upper bounds
in the four cases. At antipodes exclude each common name. To
sort names, require that name $i>0$ at a vertex has $i-1$ present
at some vertex up to and including that one.

The [replay routine](upper25_two_columns.py) takes the Glucose 4
refutation of each formula and checks the additions by unit
propagation in MiniSat 2.2 under their negations, ignoring
deletions. The following counts include the final contradiction.

| Case | Clauses | Checked additions |
|---|---:|---:|
| Within-layer edge unions at most three | 25,168 | 4,576 |
| Four opposite three | 15,102 | 93,895 |
| Four opposite two | 15,102 | 106,425 |
| Two triples with union four | 17,342 | 167,012 |

All four contradictions hold. This proves the theorem.
