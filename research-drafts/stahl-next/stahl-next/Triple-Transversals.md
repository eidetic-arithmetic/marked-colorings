# Sixteen transversal triples

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The bound

Consider three intersecting families of five-sets on twelve points,
missing at most 89 sites. Suppose green is maximal intersecting and has no transversal pair.
Then **at most sixteen triples meet every green member**. If
sixteen do so they all have a common point.

We use the [off-point bound](Eleven-Six-Support.md#consequence-at-twelve-points).
For every point $x$ at least $14+h_x$ green members avoid $x$,
where $h_x$ is the number of misses through $x$.

Let $\mathcal T$ denote the transversal triples. These intersect
one another. By maximality
every five-set containing any transversal triple is green,
so disjoint triples would extend to disjoint green five-sets.

## A star of transversal triples

Fix $x$. On the eleven other points build a graph $G$ from
the six-cliques complementary there to green members avoiding
$x$. A triple $xab$ is transversal exactly when $ab$ is absent
from $G$. Every vertex is in a six-clique by the hypothesis on
pairs. The graph has minimum degree at least five and at least
fourteen six-cliques.

In fact any such graph has at least 39 edges. Remove a vertex
of minimum degree $d$ at each step. With $n$ vertices and $e$
edges left, $d\le\lfloor2e/n\rfloor$, and the next minimum
degree is at least $d-1$. Each removed vertex accounts for at
most $\binom d5$ six-cliques not counted earlier. For $e\le38$
initially, the only possible degree sequences attaining an upper
bound of at least fourteen have two occurrences of six, two of
five and no larger degrees. Here is a complete arithmetic check.

```python
from math import comb

def test(n, e, lower, seq):
    if n == 0:
        if e == 0 and sum(comb(d,5) for d in seq) >= 14:
            assert sorted(d for d in seq if d >= 5) == [5,5,6,6]
        return
    for d in range(max(0,lower), min(n-1,2*e//n)+1):
        test(n-1, e-d, d-1, seq+[d])

for e in range(28,39):
    test(11,e,5,[])
```

Both degree-six steps must attain equality. The six remaining
neighbors at each such step form a clique, giving two distinct
seven-cliques. Their intersection has size $j$ from three to
six. The $j-3$ vertices outside their union have degree at least
five. Thus the graph has at least
$$
 42-\binom j2+5(j-3)-\binom{j-3}2\ge39
$$
edges, a contradiction. This proves that at most $55-39=16$
transversal triples can contain any one point. This local bound
does not require maximality.

## The case without a common point

Assume green maximal and the triples have no common point. Each pair $ab$ belongs to at most five
members of $\mathcal T$, since the third point must lie in
every green set avoiding $ab$.

Suppose first that $xy$ meets all triples in $\mathcal T$.
Besides triples containing both, there are two nonempty lists
of pairs, obtained by dropping $x$ or $y$ from triples containing
only that one. These lists cross-intersect and each has maximum
degree at most five. Their sizes sum to at most eleven.

* If one is a singleton the other has at most ten edges,
  by the degrees at the two points of that singleton.
* If both are internally intersecting they each have at most
  five edges, being stars or triangles.
* Otherwise one contains two disjoint edges and the opposite
  list has size at most four. If the opposite list contains a
  disjoint pair too, both sizes are at most four. If it contains
  two adjacent edges, every edge of the first list contains
  their common point or is the pair of other ends. This gives
  at most six.

Equality at eleven requires the singleton case. To reach sixteen
triples there must then also be five triples through $xy$.
Write $ab$ for the singleton on the $x$ side. Ten edges on
the $y$ side force five incidences each at $a,b$ and exclude
$ab$. Each green five-set avoiding $ya$ must be exactly the five
neighbors of $a$ in that list, and similarly for $yb$.
Both sets avoid $x,y$. Each must therefore equal the five third
points of triples on $xy$. But these points avoid $a,b$,
contradicting the transversal $xab$.

Finally suppose no pair hits $\mathcal T$. Every pair lies in
at most three triples by comparison with a triple avoiding it.
If $xy$ has three third points, the only triple avoiding $xy$
is exactly that set of three points. The same two lists now have
maximum degree at most three and the preceding bound of eleven
on their total suffices, giving at most $3+1+11=15$ triples.
Otherwise let $d\le2$ be the maximum pair degree, assuming
$\mathcal T$ nonempty. Each point belongs to at most $3d$
triples by comparison with a triple avoiding the point. Choose
a triple containing a pair of degree $d$. Every triple meets
the chosen one. Inclusion-exclusion on its points gives
at most $9d-(d+2)+1\le15$ triples, as required.

## On an eight-point support

If green has intersecting traces on eight points and no
transversal pair, at most **fifteen** distinct triples can
occur as traces in a strict improvement. For every such triple
$T$ add all five-sets containing $T$ to green. The enlarged
list remains intersecting, and $T$ stays transversal even
after maximal extension. Indeed any five-set avoiding $T$
has a disjoint five-set through $T$.

If sixteen triples occur they therefore share a point $x$.
On the remaining seven core points there are five pairs $ab$
for which $xab$ is absent. Any original green trace avoiding
$x$ meets all sixteen triples. Its complement on the seven
points must thus be a clique in this five-edge graph. The
complement has size at least two and cannot have size four.
There are five choices of a pair and at most two triangles.
Indeed two triangles on five edges must share an edge, and
their union contains no third triangle. A pair gives at most
one original green member and a triangle at most four, for a
total of at most thirteen off $x$. This contradicts the
off-point bound.
