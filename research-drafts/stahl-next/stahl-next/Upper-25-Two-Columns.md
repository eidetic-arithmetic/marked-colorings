# Two marks and five ordinary pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On thirteen points take five disjoint pairs and three more
points $u,x,y$. Give $x,y$ arbitrary nonnegative integral weights
of sum $W$. Keep the five-sets taking at most one point per pair
and **never taking $u$ with either $x$ or $y$**. Then demand
$1+e(S)$ costs exactly $5+W$ names.

In particular, for a matching of six pairs plus one free point,
the full price still holds if all the weight is supported on
the free point and one other point. Use that other point and its
partner as $x,u$ and take the free point as $y$. With one mark
this includes the [incident-square price](square-cube.md#the-price-with-one-marked-point).
Here the two restrictions through $u$ also allow two intersecting
forbidden pairs. The proof uses a version of the [two local
palettes](local-thirteen.md#a-local-alternative-with-arbitrarily-many-colors)
on just the five-cube.

## The palette alternative

Give each vertex $s$ of the five-cube a nonempty finite set $P_s$
of names. Suppose adjacent sets intersect and
$P_s\setminus P_{\bar s}$ is nonempty at every vertex, where the
bar denotes the antipode. Write $P(D)$ for the union over vertices
of $D$. At least one of the following holds.

1. Some square $D$ has $|P(D)|\ge4$.
2. Two edges $E,F$ with an endpoint of $E$ antipodal to an endpoint
   of $F$ have $|P(E)\cap P(F)|\ge3$.

We prove the alternative below. To apply it, view vertices as
full choices from the five pairs. Take one name on each such
five-set. On each edge take one name on $u$ together with the
four fixed choices. Let $P_s$ contain the vertex name and the
names on its incident edges. Adjacency gives a shared name and
the vertex name is absent from the opposite palette by disjointness.

Suppose only $4+W$ names were available. A square fixes three
choices. Their opposites together with $x,y$ miss every site
contributing to its palette. This site needs $1+W$ names, excluding
the first outcome. For two edges as in the second outcome, take
the four choices opposite those fixed on each edge. The two
four-sets are disjoint since the endpoints in question are
antipodal. Add $x$ to one and $y$ to the other. These sites must
jointly receive $2+W$ distinct names and both miss the common
palette. This excludes the second outcome too. The ordinary Kneser
coloring plus stars gives the matching upper bound.

## Proof of the alternative

Suppose both outcomes fail. **Seventeen names suffice to record
everything.** Partition the cube into eight parallel squares
by fixing the same three coordinates. Visit them in an order
with each new square adjacent to some earlier square, for instance
in increasing order of the three-bit integers. The first contributes
at most three names. Each later one shares a name with an earlier
one across a joining edge and contributes at most two new names.

Number the vertices by five-bit integers. Sort names by the first
vertex using them, with arbitrary tie breaks. Put unused names
last. There are three cases.

* Some vertex sees three names. Move it to vertex zero. Its names
  are $0,1,2$.
* Every vertex sees at most two, and an edge sees three. Move
  it to $0,1$. The endpoint palettes intersect and so are two
  pairs sharing one name. Break the tie at zero to make these
  palettes $\{0,1\}$ and $\{1,2\}$ in that order.
* Every edge sees at most two.

Run `leancap-run python3 -B upper25_two_columns.py` with python-sat
1.9.dev27. In the [checker](upper25_two_columns.py) each vertex
has its palette and a nonempty subset excluded at the antipode.
Each edge has a nonempty subset of the intersection of its two
palettes. Each edge and square also has a row containing all names
at its vertices, capped at three. For edges with antipodal endpoints
prohibit every common triple. Impose the case conditions and require
that a name $i>0$ at vertex $s$ has name $i-1$ somewhere up to
and including $s$. Glucose 4 gives three contradictions. MiniSat
2.2 replays additions by unit propagation under their negations,
ignoring deletions.

| Case | Clauses | Checked additions |
|---|---:|---:|
| Vertex | 638,195 | 12,330 |
| Edge | 659,956 | 22,937 |
| Small | 692,592 | 703 |

This proves the alternative.
