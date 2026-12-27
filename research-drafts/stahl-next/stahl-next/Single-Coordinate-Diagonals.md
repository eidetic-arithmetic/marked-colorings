# A matching criterion for checkerboard diagonals

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## One coordinate can decide each square

In the [antipodal path problem](monochromatic-steps.md#a-path-problem)
take the checkerboard signing $h(x)=\prod_i x_i$, so $m=2n+1$
is odd and every square alternates. Call a diagonal positive if
its two endpoints have positive sign. Suppose that for each pair
$i,j$ of directions there is a sign $\sigma_{ij}$ and a choice
of one of the following two tests, uniform over the parallel squares.
The indicated diagonal must be available, and both may be available.

* In the first test the available diagonal has sign
  $\sigma_{ij} x_k$ for some fixed $k\notin\{i,j\}$.
* In the second test the available diagonal has sign
  $\sigma_{ij}\prod_{k\notin\{i,j\}} x_k$.

The test, coordinate and multiplier may all vary with the pair.
Then there is a positive route using $m-1$ directions. In particular
this excludes any palette saving admitting such a choice of short
diagonals under the checkerboard signing.

## A criterion for more general tests

Choose a matching $M$ of $n$ pairs of directions, leaving one
direction unused. For each $e\in M$, let a sufficient condition
for availability of its positive diagonal be
$$
                      \prod_{i\in T_e}x_i=\sigma_e ,
            \qquad T_e\cap e=\varnothing.
$$
Write $G_e$ for the pairs of $M$ meeting $T_e$ in exactly one
direction. Suppose

* every $G_e$ has size at most one, and
* the equations with $G_e=\varnothing$ have a common solution
  among the positive vertices.

Then we can take a positive route using precisely the pairs of $M$.

Indeed fix such a solution $z$. We may change the initial vertex
by flipping any selection of whole pairs at $z$ without disturbing
its sign or these equations. When $G_e=\{f\}$, draw an arrow
$e\to f$. The equation for using $e$ is satisfied exactly when
$e$ is before $f$ or exactly when it is after $f$, according to
the initial value of its test. Flipping $f$ initially reverses
all the before/after requirements pointing to $f$ and no others.

Each vertex in the arrow graph has outdegree at most one and there
are no loops. In each component containing a directed cycle choose
a total order of its cycle vertices. Set the initial flip at each
cycle vertex to obtain this order on the arrow entering it from
the cycle. This works even for a two-cycle, where the two requirements
can be made to prescribe the same order. Set any remaining initial
flips arbitrarily. Every edge outside the cycles lies in a tree
attached at one vertex or in a component that is a tree. Hence
the prescribed comparisons are acyclic. Any extending total order
works, proving the criterion.

## Choosing the matching

For the first result choose a uniformly random matching of $n$
pairs and one singleton. For a particular pair conditional on
its inclusion, the singleton is uniform among the $m-2$ other
directions. Thus the expected number of chosen first tests whose
coordinate is the singleton is at most $n/(m-2)<1$ for $m\ge5$.
Choose a matching with none. Each chosen first test then has
$|G_e|=1$. For a second test $G_e$ is empty and on a positive
vertex its equation is simply $\prod_{i\in e} x_i=\sigma_e$.
These concern disjoint pairs, and the singleton can fix the
overall sign. The criterion applies. For $m=3$ one positive
diagonal suffices and is available on one of two opposite squares.
