# A relative degree on the spheres of short visits

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Two rows at a critical pair](Tree-Critical-Pair.md#the-collapsed-solution) ·
[The time simplices](Tree-Frequencies.md#a-common-zero-on-the-time-simplices) ·
[Counting by local degree](Tree-Moment-Degree.md#the-signed-count-before-taking-the-limit)

## The relative count

Let $m=2s+1\ge3$, $a=2s$, $n=2m$ and $l=2m-1$.
Choose two points $p,q$. A visit is **equal** if both points
are present or both absent, and **mixed** otherwise.
Use the [time simplices](Tree-Frequencies.md#a-common-zero-on-the-time-simplices)
of spanning tree paths of $l$ exchanges. The equal faces are
all their faces with only equal visits having positive time.

On the equal faces take any $s$ smooth compatible complex tests
$G_i$, $1\le i\le s$, of frequencies $\pi(2i-1)$. Assume
they have **no common zero on the equal faces**. The tests
can use the colors and identities of those visits.

On the $4s$ points off $p,q$ take any ordered geodesic
$U_0,\ldots,U_a=\bar U_0$ with exchanges $x_j\to y_j$.
There are $(4s)!$ such orders, denoted by $U$. Use the
two lists
$$
             A_j=\{p,q\}\cup(U_{j-1}-x_j),\qquad
             B_j=U_{j-1}+y_j,\qquad 1\le j\le a .                \tag{1}
$$
Take the sphere $\sum_{j=1}^a |z_j|=1$ in $\mathbb R^a$.
In increasing order of $j$ visit $A_j$ for time $z_j$ when
positive and $B_j$ for time $-z_j$ when negative. Omit
zeros. Use time zero for the beginning of the list and
continue by complements. These schedules lie on the equal
faces, as proved below. Write $D_U(G)$ for the degree of
$G/\|G\|$ on this sphere, normalizing the orientation so that
the lowest $s$ odd Fourier tests of $\phi_p$ have degree one.

**The identity is**
$$
                      \sum_U D_U(G)=(4s)! .                      \tag{2}
$$
In particular these are degrees on the entire spheres,
including all choices of side at every simultaneous pair.
The all-positive and all-negative sectors retain the
entire first and second rows from (1), respectively.

A consequence is a sharp uniqueness property. For any
antipodal sign $h$ on the equal sets, unless $h=\pm\phi_p$
there, some equal face has at least $2s+1$ alternating
visits of $h$, as counted with the complementary continuation.
For the two exceptional signs there can be at most $2s-1$.

## The mixed calibration

On all time simplices use the $s$ functions
$$
      F_i=\int_0^1 \phi_p(t)\,\mathbf1_{\rm mixed}(t)
                            e^{\pi i(2i-1)t}\,dt .
$$
At a common zero of these functions, if any mixed time is
positive then at least $m$ mixed visits alternate in $\phi_p$,
by the [masked sine-product argument](Tree-Frequencies.md#a-class-with-many-alternating-visits).
Those visits alternate in $\phi_q$ as well. Hence both points
have degree at least $m$ in the point tree. The excess degree
budget forces both degrees to be $m$ and every other degree
to be one. This is a double star with central edge $pq$.

When all time is mixed, its alternating visits force the
precise collapsed schedule from the
[critical double star](Tree-Critical-Pair.md#the-collapsed-solution).
Here are the details. A gap between successive mixed visits
has to change both center memberships if they alternate.
The $m$ alternating visits use all $m$ changes at each
center. Every exchange uses a center, so between any two
successive selected visits there is either the central
exchange or one exchange at each center. In the latter case
the only intermediate visit is equal. There are therefore
exactly $m$ positive-time visits. The $m$ jumps are regularly
spaced, since the [Blaschke lift](Tree-Blaschke.md#odd-blaschke-products-for-step-signs)
of the sign with $m$ jumps has its first $s$ odd coefficients
zero. Its product of degree $s$ has a zero of order $s$ at
zero, hence is a phase times the monomial of degree $s$.

Normalize by putting $pq$ at time zero with $p$ entering.
The ordinary points then follow exactly some $U$ as above.
At $j/m$, $1\le j\le a$, the two disjoint exchanges may
be separated in either order. Using the absent center
first gives $A_j$ and using the present one first gives
$B_j$. There are no further choices since the center states
and the two leaves of the step are fixed. Thus deleting
all mixed visits gives every schedule used on the sphere
in (2).

Conversely the lowest $s$ odd tests of $\phi_p$ on the equal
faces are nonvanishing. Alternating equal visits in $\phi_p$
must alternate between both present and both absent, requiring
at least two exchanges per gap. Even with the closing gap,
$2m$ exchanges are unavailable.

## Pulling the tests back from the equal faces

For total equal time $r>0$, compress the clock by retaining
only equal intervals, in their own order, and dividing their
lengths by $r$. Use the following translation convention.
The new time at $t$ is $t+\Delta(t)$ where $\Delta$ is the
continuous period-one primitive of
$\mathbf1_{\rm equal}/r-1$ with mean zero. Translation of the
original times by $u$ translates the new times by $u$.
The compressed schedule is an equal face of the same simplex.

Write $\widetilde G$ for the tests $G$ on this schedule,
multiplied by $\exp(-1/r)$, and set $\widetilde G=0$ at $r=0$.
The new tests are compatible. The mean-zero primitive is
unchanged by deletion of a zero interval. On each simplex
the compressed durations and the values of the primitive
at visit times are rational functions of the original
durations, with denominators powers of $r$. The flat factor
gives smoothness up to $r=0$, since every derivative before
that factor is bounded by a power of $1/r$.

The common zeros of $(F,\widetilde G)$ are now exactly the
collapsed schedules just described. In particular no other
faces enter the count. We compute their contributions
including all the sides meeting there.

## Gluing the simultaneous exchanges

Work near a collapsed schedule for one $U$. Besides the
central time zero use coordinates $u_j$ for the shift of
the midpoint of the $j$th pair from $j/m$, and $z_j$ for
the gap between its times, positive if $A_j$ is exposed
and negative if $B_j$ is exposed. For each point of the
collapsed locus, the $2^a$ chronological choices thus give
all orthants in a ball with coordinates $(u,z)$.

These balls have constant signed multiplicity with this
orientation, independent of $U$. Interchanging the two
exchanges of a pair preserves the point tree and its
degrees and negates its signed mass, by the
[disjoint cancellation](Tree-Retractions.md#the-local-rules).
It also negates the determinant of the time coordinate
change. Hence the common faces glue with opposite boundary
orientations. A different $U$ simply relabels the other
points, preserving the signed weight by the matching signs
of the sphere orientation and Hodge star. The time
coordinate conventions are identical. The central
normalization forgets the same $2l$ cuts and complementary
choices at every such ball. The orientations agree under
these changes, since cyclic rotation of $l$ times is even
and translations give complex rotations at a zero.

There are no other incident simplices of positive tree
weight. Indeed every containing tree path has both center
degrees at least $m$, and the $m$ observed gaps force the
unique choices up to the stated interchanges. Inside the
balls the tests fit continuously across the orthants.

For $z=0$ the derivative of $F$ in $u$ at the origin is
invertible. Apart from nonzero real column factors its
columns are
$$
                    \big(e^{\pi i(2i-1)j/m}\big)_{i=1}^s,
                                 \qquad 1\le j\le a.
$$
Append the conjugate rows and remove a phase from each
column. This is a Vandermonde matrix on the $a$ distinct
numbers $e^{2\pi i j/m}$, proving real invertibility.

When $z\ne0$, the direction of $\widetilde G$ is its
sphere map on $z/\sum|z_j|$ up to a time translation.
The translation has a continuous real lift, given by the
compressed time at the central exchange. Homotope that
translation linearly to zero on the punctured $z$ space.
The flat factor guarantees continuity of the tests through
$z=0$, and the tests never vanish for $z\ne0$. Thus one
can also replace $F$ by its linear part in $u$ on $z=0$,
by straight interpolation on a small ball. No boundary
zero can occur. The result is a product map, whose local
degree is $D_U(G)$ times one fixed sign by the invertible
first factor.

## Comparison of the local degrees

The [local degree calculation](Tree-Moment-Degree.md#the-signed-count-before-taking-the-limit)
applies to these glued balls. Explicitly, excise smaller
balls about the zeros and use the same normalized connection
on their complement. On the original faces the Stokes
terms cancel by the cyclic deletion law. Near the excisions
this also follows directly from the opposite boundary
orientations of the glued orthants.

For the local term one may take the comparison connection
to be flat in still smaller balls. Indeed the central
exchange time is a common local coordinate there and its
differential is a flat connection. Interpolate with the
canonical connection by a smooth cutoff supported inside
each glued chart, constant near its center. Use the same
cutoff in the $(u,z)$ coordinates on every orthant and
transport it to every cut. This preserves tangential
compatibility, including on the glued faces. By
[connection independence](Tree-Frequencies.md#a-common-zero-on-the-time-simplices)
the total curvature integral is unchanged. On the section
of central time zero the comparison connection now vanishes
near the excision. The only local boundary term is the
pullback of the angular form on the unit sphere by the
normalized tests. Integrating over the orthants gives the
ordinary degree of the glued map times one nonzero constant,
as in the local degree calculation. This also avoids any
regularity assumption on the zero itself.

Consequently $\sum_U D_U(G)$ is independent of the
nonvanishing tests on the equal faces. Taking the lowest
odd tests of $\phi_p$ gives (2), once their degree one
on each sphere is verified.

## The degree of a scalar test

For an antipodal sign $h$ on equal sets, write $G(h)$ for
its first $s$ odd Fourier integrals. These have no common
zero on any of the spheres, since there are at most $a$
visits there. On a sphere their normalized degree is
$$
                D_U(G(h))=
                   \prod_{j=1}^a\frac{h(A_j)-h(B_j)}{2}.           \tag{3}
$$
This assertion about an individual sphere does not assume
nonvanishing on the other equal faces.

To prove it, move the signed mass of each interval to its
midpoint by linear interpolation between uniform mass and
an atom of equal size. Then move the atoms linearly to the
fixed times $(j-1/2)/a$. At every stage the nonzero masses
are still ordered in the antiperiod. Their signs have at
most $a-1$ changes including the twisted closure, since the
number of changes is odd. A product of sines with roots in
the intervening gaps, using shared endpoints when necessary,
therefore pairs nontrivially with this signed measure.
The atoms stay strictly inside the constant sign pieces or
strictly separated in order. Thus the odd integrals never
vanish together.

At the fixed times their real coefficient matrix is
invertible by the same Vandermonde argument. Removing it
leaves the coordinate map
$$
         z_j\longmapsto
         \begin{cases}
            z_j h(A_j)& z_j\ge0,\\
           -z_j h(B_j)& z_j<0 .
         \end{cases}
$$
This is the identity for $\phi_p$, fixing the orientation
in (2). If the two signs agree in one coordinate the image
misses an open hemisphere after normalization. Otherwise
the degree is the product of the diagonal signs. This proves
(3).

Suppose $G(h)$ is nonvanishing on the equal faces. Then
(2) and (3) force $h(A_j)=-h(B_j)$ for every $U,j$. On
sets containing $p,q$ this means agreement of the colors
at **any two disjoint residual $(a-1)$-sets**. Indeed after
complementing $B_j$ its residual set is disjoint from that
of $A_j$, and any such disjoint pair occurs by relabeling.
The disjointness graph is connected. Two Johnson neighbors
have a common disjoint set, since their union has size $a$
on $2a$ points. Thus $h=\pm\phi_p$. For every other $h$
a common zero exists, and the sine-product argument gives
the alternating visits claimed at the start.

For the one-change question a different nonvanishing test
on the equal faces is needed. The linear scalar test in (3)
compares the two choices at each individual slot. A
[monochromatic-row detector](Tree-Critical-Pair.md#a-test-that-detects-a-monochromatic-row)
must also see the agreement across different slots.
