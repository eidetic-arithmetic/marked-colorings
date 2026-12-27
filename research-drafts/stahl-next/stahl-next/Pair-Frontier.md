# The exact convex tradeoff for two colors outside a pair

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

Select two points $a,b$ among twelve. Write $V$ for the other ten.
Take any two intersecting families of five-sets, red and blue. Count
the sites outside their union in three layers.

* $u$ counts the five-sets on $V$.
* $v$ counts the extensions of four-sets on $V$ by $a$.
* $w$ counts the extensions of four-sets on $V$ by $b$.

The convex hull of the possible triples, enlarged by the nonnegative
orthant, has the following eight vertices.
$$
\begin{array}{rrr}
 u&v&w\\ \hline
 0&100&100\\
 45&75&75\\
 56&70&70\\
 252&0&0\\
 100&0&150\\
 100&150&0\\
 105&0&140\\
 105&140&0
\end{array}
$$
Thus for **every nonnegative weighting of the three layers** the
minimum is attained by one of the constructions below. The complete
facet list consists of nonnegativity, the five inequalities
$$
\begin{aligned}
 u+v&\ge100,\\
 4u+5v+2w&\ge700,\\
 20u+29v+15w&\ge4200,\\
 20u+35v+21w&\ge5040,\\
 140u+177v+75w&\ge25200,
\end{aligned}
$$
and their images under $v\leftrightarrow w$.

## Consequences for three colors

The minimum of $u+v+w$ is **195**, attained only at $(45,75,75)$
in these coordinates. Set $s=u+v+w-195$. Evaluating on the eight
vertices and the coordinate rays gives
$$
 45-9s\le u\le45+11s,\qquad
 |v-75|,|w-75|\le5s,\qquad 5|v-w|\le14s.
$$
For instance the first two bounds on $u$ come from
$10u+9(v+w)\ge1800$ and $10u+11(v+w)\ge2100$.

In a partial proper three-coloring let $m$ count all misses, let
$m_{ab}$ count those containing both points and $m_a$ those
containing $a$ alone of the two. Let $t$ count green sites outside
the both-point layer and $g_a$ count green sites avoiding $a$.
Erase green. The displayed bounds apply with
$s=m-m_{ab}+t-195$. In addition $5u+4v+5w\ge900$ gives
$$
       4t+g_a\ge900-5m+5m_{ab}+m_a,
$$
since on the left of this facet consequence each site outside
the both-point layer has weight four plus one if it avoids $a$.
Interchange the two points for the other bound.

Suppose $m\le89$ and $ab$ meets every member of green. Let $h,k$
count green sites in the $a$ and $b$ extension layers. Then
$$
 h+k\ge106,\qquad 4(h+k)+\min(h,k)\ge455,\qquad \min(h,k)\ge11.
$$
The last inequality uses $u+v,u+w\ge100$. In the case $h+k=106$
there are exactly 45 ordinary misses and the two extension layers
have $75-h,75-k$ misses. These statements also apply when starting
with three possibly overlapping intersecting families and counting
all of green, by giving green priority and resolving any other ties.

## Attainment

Use only sites in the three layers being tested.

* For $(0,100,100)$ take strict majorities on the two halves of
  a partition of $V$ into five-sets. The uncovered four-sets split
  two and two.
* For $(45,75,75)$ fix a triple $T$ of $V$ and a point $x$ outside
  it in $V$. Blue uses a strict majority of $T$. Red takes all
  ordinary sites avoiding $T$, and on all layers it also takes
  sites containing $x$ and at most one point of $T$. A site of
  the latter kind uses at least three points of $V-T$, so meets
  every ordinary five-set there. Within the latter kind the point
  $x$ is common. The ordinary misses avoid $x$ and use just one
  point of $T$, giving $3\binom64=45$. Extension misses avoid $x$
  and use at most one point of $T$, giving
  $\binom64+3\binom63=75$ on each layer.
* Stars at two distinct ordinary points give $(56,70,70)$.
  Stars at $a,b$ give $(252,0,0)$.
* For $(100,0,150)$ take a five-set $T$ of $V$. Red uses a strict
  majority of $T$. Blue requires at least four points of $V-T$
  on the ordinary and $b$ layers, and at least two on the $a$
  layer. Any two blue sites meet in $V-T$ or at $a$. The ordinary
  misses use two points of $T$, and the $b$ misses use one or two.
* For $(105,0,140)$ take a triple $T$ of $V$. Blue uses a strict
  majority of $T$. Red takes the ordinary sites avoiding $T$ and
  the $a$ extensions with at most one point of $T$. These two
  types meet since they use five and at least three points,
  respectively, of the same seven-set. The ordinary misses use one
  point of $T$. The $b$ misses use at most one.
* Swap $a,b$ for the remaining two vertices.

## Weighted certificates

Use the [two-color graph](Seven-Point-Traces.md#a-graph-for-an-arbitrary-two-color-residual-problem)
with the ordinary points as a single part and $a,b$ as singletons.
Omit any layer of weight zero. The two copies of each site have
equal positive weight. Opposite shifts within a part preserve
each layer and do not decrease covered weight. Indeed the
ordinary union argument applies separately to each layer.
Consequently the maximum covered weight equals the maximum
weight of an independent set of the graph.

The [branching rule](Seven-Point-Traces.md#branching-by-whole-families-of-shifts)
applies without change. When a descendant is inserted, its only
possible cost is removing the opposite copy of equal weight.
The proof there that absent descendants have absent opposite
copies whenever the ancestor survives depends only on the
deletions and still applies.

For an induced graph on a surviving set $S$ write $c(S)$ for its
total weight. On the double cover of this graph, give nonnegative
flow to edges $(x,y)$, with total flow at each vertex in each copy
at most its weight. If the total flow is $f$, any independent set
has weight at most $c(S)-f/2$. Every unit of flow needs at least
one endpoint outside the independent set, and each such vertex can
pay its weight in each of the two copies.

A second certificate is an independent $T\subseteq S$ such that
every vertex of its neighborhood sends its full weight to $T$.
There is a maximum independent set containing $T$. In any
independent set, remove all selected neighbors of $T$ and insert
all missing members of $T$. The removed vertices send their full
weight to previously absent vertices of $T$, whose receiving
capacities bound that weight.

The [weighted checker](weighted_shift.hpp) searches for flow by
alternating paths. It checks both certificates explicitly before
using them. Their application does not require optimal flow.
The graph construction uses the existing
[shared checker](shift_graph.hpp) with target zero so that only
initialization runs before the weighted recursion.

## Replay

The [program](pair_frontier.cpp) first computes the facets of
the hull of the eight constructions plus the orthant. A supporting
lower normal is nonnegative. A facet contains at least one of the
eight points. At any such point the differences to the other points
on the facet, together with the coordinate rays parallel to the
facet, span its two directions. Hence cross products of all ordered
pairs of differences or rays suffice. Divide by the gcd, keep
supporting lower normals and identify the two orders of the
extension layers. A facet through the origin in its supporting
plane requires a zero coordinate on its whole face and is a
nonnegativity facet. Each coordinate does vanish on some vertex.

For each positive right side $d$, the graph then excludes coverage
of weight at least the total tested weight minus $d$ plus one.
These exclusions prove all the claimed inequalities, hence also
the reverse inclusion in the constructed hull.

With GCC and assertions enabled run

```sh
leancap-run g++ -std=c++17 -O3 -march=native pair_frontier.cpp -o /tmp/pair_frontier
leancap-run /tmp/pair_frontier
```

The replay reports

```text
1 1 0 bound 100 nodes 25
4 5 2 bound 700 nodes 83
20 29 15 bound 4200 nodes 57
20 35 21 bound 5040 nodes 41
140 177 75 bound 25200 nodes 75
```
