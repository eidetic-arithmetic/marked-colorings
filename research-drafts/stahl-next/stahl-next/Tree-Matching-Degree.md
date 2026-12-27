# The signed moment equations on one fixed matching

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The signed degree](Tree-Moment-Degree.md#the-degree) ·
[Step signs](Tree-Blaschke.md#odd-blaschke-products-for-step-signs) ·
[The word obstruction](Tree-Word-Barrier.md#an-exact-extension-with-arbitrary-geodesic-words)

## The obstruction

Take $m=k+1\ge2$ and fix **any one matching** of $2m$
points. On the torus of its timed geodesics normalize point
one to enter at time zero. In each other pair $E$ choose
one point whose entrance time $t_E$ is recorded modulo two.
This gives the torus $(\mathbb R/2\mathbb Z)^k$. It includes
simultaneous exchanges. Both orientations of each exchange
occur by allowing both lifts of each time modulo one.

Consider the [signed moment equations](Tree-Moment-Degree.md#the-degree)
on this torus alone. The targets $T_j$ can now be **arbitrary
continuous functions on the torus**. Allow continuous
circle-valued phases $\beta_p,\gamma_p$ there of winding zero
on each coordinate circle. This includes all restrictions from
the full tree theorem. Use distinct positive radii below one
with $a_1$ largest.

For each assignment of radii there is an integer degree
on this matching, independent of the targets and phases.
Averaged over the $(2m-1)!$ assignments of the other radii to
points $2,\ldots,2m$, the **signed** degree has absolute value
$$
                         2^k k!\,(2k-1)!! .                      \tag{1}
$$
In particular there is an assignment working for **all** the
targets and phases on this one matching. For piecewise smooth
data and almost every perturbation $v$, the equations have a
solution with distinct times and strictly positive weights.
For continuous data with no perturbation, allow simultaneous
events and nonnegative weights.

This locates a limitation of the degree argument. When $m$ is
odd the product of the membership signs of one point per pair
is an antipodal signing even on the full middle layer. On the
chosen matching **every exchange changes sign**. For $m$ even
use just $m-1$ pairs. For $m\ge3$ these examples exclude a
one-change geodesic on that matching, although the moment
equations still work there. Any use of the signed total to
force one change must retain more information.

## The circle phases have zero winding

An invariant compatible circle-valued function on all tree
times restricts to a nullhomotopic function on the matching
torus. To see this, bring all events except one to time zero
modulo one. This does not change the winding on the coordinate
circle of the remaining event.

Write $a(X,Y)$ for the increment of a continuous real lift of
the argument along the path with durations $1-u,u$ at $X,Y$
as $u$ goes from zero to one, with complementary continuation.
The path runs between the single-visit states of $X$ and $Y$.
Invariance identifies the single-visit states for $X,\bar X$.
For three distinct mutually adjacent middle sets $X,Y,Z$,
$$
                   a(X,Y)+a(Y,Z)=a(X,Z) .
$$
Indeed the triangle of durations on those sets is available.
The first two exchanges use one common point as center. After
these steps continue the star at that center, using the
remaining leaves in alternating order. When the center starts
absent, the first two leaves are present then absent, leaving
$m-1$ present and $m-2$ absent leaves. The other case is
complementary. This constructs a supporting tree for every
ordering of the triangle. The argument lifts over its
duration simplex, proving the identity.

Interchanging $Y,Z$ now gives $a(Y,Z)+a(Z,Y)=0$. Every
adjacent pair belongs to such a triangle. As the remaining
event time runs once around its circle of length two, its
first unit gives the two-visit path for adjacent sets in
one direction and its second unit the path in the other
direction. In fact each unit increases the duration of the
first visit from zero to one, and the two visits interchange
at the next unit. Thus the total increment vanishes. The
coordinate circles generate the fundamental group, proving
the assertion for both phases.

## The boundary at a zero weight

Keep a fixed order of the pairs with the pair containing
one first. Use these coordinates on the torus and the edge
coordinates in the [degree formula](Tree-Moment-Degree.md#the-degree).
Each directed tree with point labels gives a copy of the
product of the torus with the closed positive orthant in
$\mathbb R^k$. Give it multiplicity
$$
          \det D\ \prod_E o_E!\prod_p(2s_p-1)!! ,
$$
where $D$ is the reduced incidence matrix, $o_E$ the
outdegree and $s_p$ the number of times point $p$ labels
an incoming arrow at its pair. Use the same order of edges
for the weights and the columns. The order of the pairs
used to read the torus may replace chronological order
because both the row orientation of $D$ and the order of
the time coordinates change by the same sign. Translations
of time by one in any one coordinate only change which
point of that pair enters during the first unit.

At a codimension-one face forget the arrow with weight
zero. There are now two components $A,B$ of events. Use
the order with the missing arrow last for every completion.
The formula for the map on this face is independent of the
completion. The incidence signs for all completions from
$A$ to $B$ agree, since any two last columns differ by
a combination of the forest columns. Reversing the direction
negates that sign.

Write the degrees for the forest before adding the arrow.
The sum of the additional multiplicative factors for the
completions from $A$ to $B$ is
$$
   \left(\sum_{E\in A}(o_E+1)\right)
   \left(\sum_{F\in B}\sum_{p\in F}(2s_p+1)\right)
                   =(2|A|-1)(4|B|-2).
$$
It is unchanged on exchanging $A,B$. Thus the signed boundary
cancels **without ever changing the matching**.

## Degree on this torus

The sum of maps on these weighted domains is proper,
uniformly through homotopies of the targets and phases.
Indeed normalize any unbounded weights by their sum, pass
to limits, and group equal nodes $\gamma_p a_p z_E$.
The distinct radii imply all terms in a group have the
same $p$, hence the same nonzero phase $\beta_p c_p$.
The grouped columns are independent by the Vandermonde
determinant at at most $k$ nonzero nodes. A normalized
nonnegative combination cannot give zero.

Consequently the weighted sum defines an integer degree.
For example, push forward the locally finite oriented
fundamental chains, using the just-proved cancellation
of the faces. The resulting class in locally finite
homology of $\mathbb C^k$ is a multiple of its orientation
class, and a proper homotopy gives the same multiple by
the prism construction. Equivalently one can truncate the
weights uniformly over a ball of target values and use
relative degree. Phase windings zero allow homotopy to
one. The targets may be taken to zero. For piecewise smooth
data the degree at generic $v$ is exactly the weighted
regular count, since zero weights, collisions and seams
between time orders give lower-dimensional images.
Here piecewise smooth means smooth up to the faces of
a finite subdivision. Nonzero degree gives surjectivity
also for continuous data by properness.

Take phases one and targets zero, and sum these degrees
over the $(2m-1)!!$ matchings. This is precisely the
[signed count](Tree-Moment-Degree.md#the-degree), of
absolute value $(2k+1)!(2k-1)!!$. Permuting the point
names other than one permutes the matchings transitively
and transports the radii. It preserves the total **with
sign** by the two compensating orientation changes above.
Averaging first over these permutations makes the degree
the same at every matching. Division by $(2m-1)!!$
gives (1). No equality between individual assignments
of radii is needed.
