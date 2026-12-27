# One spare name per marked pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $G$ be a connected graph with an odd cycle. Take five points
$T$ of nonnegative integer weights $w_i$ totaling $W$. At each
vertex $v$ of $G$, assign to each pair $I=ij$ of $T$ a set
$M_I(v)$ of $d_I=w_i+w_j+1$ names out of the same $W+3$.
Require the sets at $v,I$ and $u,J$ to be disjoint whenever
$uv$ is an edge and $I,J$ are disjoint. Suppose for each $I$
that the union over $v$ has size at most $d_I+1$.

There is a partition of $T$ into a triangle and two other points
$a,b$. On **all nine pairs other than $ab$** the sets are constant
throughout $G$. They have the following form at every vertex.

* One name occurs on the triangle.
* For each point there is a group of names used on all pairs
  through it. The group sizes on the triangle are $w_i$ and
  at $a,b$ they are $w_i+1$.
* These groups and the triangle name partition the names.
  At $ab$ use all but one name of the two groups there.
  The omitted name may vary.

In particular, for a triangle point $i$ there are just $w_i$ names
absent from all entries on pairs avoiding $i$, at **every** vertex.

In the [local family on five marks](five-blocks.md#theorem)
this has a useful consequence. Take the disjointness graph of
any collection of active triples. If they all avoid a fixed
active pair $F$, each component containing even one triple
with an opposite active four-set is bipartite. Indeed,
$K_{ij}(F)$ from the [pair test](five-blocks.md#pairs-that-exclude-one-label)
is a common list of size $d_{ij}+1$. The sites on that four-set
with a mark $i$ need $w_i+1$ names absent from all the opposite
entries avoiding $i$, which the theorem forbids on an odd component.

## Taking a majority

Take an odd cycle. Keep for each pair the names occurring on a
strict majority of its vertices. At least $d_I$ names survive,
since each vertex misses just one name of a fixed list of
$d_I+1$ and at most one name can be missing at a majority.
Keep exactly $d_I$ survivors, writing $M_I^*$. For disjoint
pairs these sets are disjoint. Otherwise two strict majorities
overlap after rotating one by a step on the cycle.

Thus each name occurs in an intersecting graph of pairs on $T$.
The total number of occurrences is $4W+10$, two below the
bound of four per name. Some graph is a triangle, since
[assignment to star centers](five-blocks.md#a-color-on-three-copies-of-the-pairs)
is impossible for all the names. All other graphs are stars
or triangles. A triangle costs one of the two units of shortfall,
so either there are two triangles and all stars full, or one
triangle and a single missing edge in a star.

Write $r$ for the number of triangles, $u_i$ for the number
of stars centered at $i$ minus $w_i$, $h_i$ for the number
of triangles through $i$, and $e_i$ for the number of omitted
star edges incident to $i$. Comparing the demand over the
four pairs through $i$ with the star and triangle counts gives
$$
      \sum_i u_i=3-r,\qquad
      3u_i=1+r-2h_i+e_i .
$$
For $r=2$ this forces all $h_i=0$ by reduction modulo three.
For $r=1$ it forces $e_i=0$ on the triangle and $e_i=1$
at the two remaining points, with $u_i=0,1$ respectively.
This proves the claimed form for $M^*$.

## Propagating an extra name

On any pair $I\ne ab$, each name outside $M_I^*$ occurs in some
$M_J^*$ with $J$ disjoint from $I$ and $J\ne ab$. For a star
center outside $I$ there are two possible pairs through the
center on the other three points, at most one of them $ab$.
For the triangle name, if needed, at least two triangle points
lie outside $I$.

Suppose now $M_I(v)\ne M_I^*$ on such a pair. The extra name
used is **fixed by $I$** since the common list has only one
spare. Choose $J$ for this extra name as above, once per $I$.
Every neighbor of $v$ must differ from $M_J^*$ in its entry
on $J$. Consequently for every length $l$ there is a single
pair $I_l\ne ab$ on which **all** endpoints of walks of length
$l$ from $v$ differ from the majority choice.

For one length the endpoints include the entire chosen odd cycle.
Indeed walk to it and reach any of its vertices by either parity
of length around it, padding by backtracks. The extra name at
$I_l$ then occurs at every cycle vertex. Yet it occurs in
$M_J^*$ at a disjoint pair $J$ and so appears there at some
cycle vertex, contradicting the edge rule. Thus every entry
off $ab$ is fixed.

On $ab$ the pairs of the triangle at any neighbor exclude all
but the two outside groups. The size determines that just one
name of those groups is omitted. Finally, for a triangle point
$i$, the pairs avoiding $i$ see the triangle name and all groups
other than its own already on the fixed entries. This proves
the theorem.
