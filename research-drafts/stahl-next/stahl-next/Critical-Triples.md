# Which pairs can one name prevent us from merging?

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Astra found
the critical triple reduction, the disjoint missing events and
the quadratic rank bound. The crossing of two faces and incidence
count below give an elementary proof of the order-seven step,
using the established computer-assisted rank-five theorem.

[Rank five](Recovery-913f.md#what-is-established) · [Common core](Junta-Descent.md#the-exterior-consists-of-exact-stars)
· [Two residual names](Two-Name-Sign.md#no-saving-with-two-unrestricted-names-and-increasing-core-predicates)

## The full trace problem

Put nonnegative integral marks of sum $W$ on a set $K$.
For each $X\subseteq K$ require a list $P_X$ of at least $1+e(X)$
names from a single palette of $W+3$. Require
$$
 P_X\cap P_Y=\varnothing
 \quad\text{if}\quad X\cap Y=\varnothing,\quad |K-(X\cup Y)|\le2.  \tag{1}
$$
Include the case $X=Y=\varnothing$ when applicable.
A name is good if its accepted masks are nonempty and pairwise
intersecting, allowing the family itself to be empty. Otherwise
call the name bad. Order at most $D$ means membership depends on
at most $D$ specified coordinates, possibly different for each
name. No requirement on a good name is needed beyond its
intersection property.

**Theorem.** There is no such system if every bad name has order
at most seven. In general, if all bad names have order at most
$D\ge7$ and there is a system, one can obtain one on $s$ coordinates
by merging points, preserving all names at all retained masks,
with
$$
              13\le s,\qquad \binom{s}{2}\le \tfrac32 2^{D-1}.   \tag{2}
$$
In particular the universal upper bound on the number of
points after merging is $O(2^{D/2})$, independent of the marks
and the number of names. Every merger in the proof retains a
literal subcube obtained by tying coordinates together.

**Application to width two.** Suppose $|K|\le k$ and the marks
of the $2k+2$ point problem are on $K$. Take any number of names
with intersecting nonempty traces on $K$, and let each other
name be determined by at most seven points in $K$. There is no
saving. Extend the first names to all lifts of their accepted
traces. Now every list depends only on the trace. All traces
occur, and the exterior sizes $k-|X|,k-|Y|$ of two disjoint
traces fit disjointly precisely under the second condition in
(1). Conversely any system satisfying (1) gives a saving at
every rank $k\ge |K|$ by reading the trace.

In particular at $n=2k+2\ge 3\cdot 2^{224}$, a saving cannot
consist entirely of names of order at most seven, even with
marks on all points. Apply the common core theorem with
$D=7$, $h=2$, $q=0$. Its first size bound gives $|K|\le k$.
Remove the exact exterior stars with their marks. Every
remaining name depends on the core and still has order at
most seven there. To see this last detail, with the stated
size bound any two core masks agreeing on the original seven
coordinates can both be completed while avoiding those of the
seven outside the core. The numerical hypothesis comes from the
common core theorem.

## A merge tests precisely the triples through its pair

Merge two points by summing their marks, using the old list
containing both or neither according as the new point is in or
out. Demands are unchanged at the retained masks. A violation
of (1) must come from two originally disjoint masks leaving
**three** points unused, including both merged points. Conversely
any two such masks sharing a name forbid the merge.

Call the three unused points a critical triple of the shared
name. Each of the three points belongs to every determining
set of the name, since otherwise one could put that point on
one side, violating (1). Merging never makes a good name bad
and never increases the order of a name.

Merge while possible. If the resulting ground has $s\le12$
points, add unmarked points to make twelve and read the lists
on the traces of five-sets. Disjoint five-sets leave just two
points, so (1) would give a forbidden saving at rank five.
Thus $s\ge13$, and every ordinary pair lies in a critical
triple. This much uses no order bound at all.

## Missing names and quadratics

At opposite masks the two demands sum to $W+2$. As the lists
are disjoint, at most one name can be absent at both.
The events of being missing, one per name, are therefore
disjoint under a uniform random mask.

We can suppose $D\le s$ by reducing $D$ if necessary.
For each name with critical triples, pad its determining set
to $D$ coordinates. Use these coordinates in this section.
The projected predicate still satisfies (1) for this one name
by dividing the unused exterior points between two disjoint
masks. A critical triple $T$ is witnessed by opposite corners
$A,A+T$ of a three-face where $A$ is accepted and the complement
of $A+T$ is accepted. The six other vertices of this face are
all missing this name on **both** sides, by (1). The opposite
face has the same property.

Write $b$ for the number of ordinary pairs in the union of the
triangles on the critical triples of this name. Form components
by joining triples sharing a pair, and write $c$ for their
number. Let $m$ count the complementary pairs of missing masks
on these $D$ points. Then
$$
             m\ge 1+b-c,\qquad c\le b/3.                         \tag{3}
$$
Indeed restrict the constant and the $b$ quadratic sign monomials
$z_i z_j$ to the missing masks, using $z_i=\pm1$ as membership
signs. These functions descend to complementary pairs.
In any linear relation over the reals the three coefficients
on each triangle are equal. To see this, restrict the combination
to its witnessing face. Only the all-minus and all-plus corners
can have nonzero values. These values agree because the cubic
coefficient is zero. Their contributions to the three pair
coefficients are consequently equal, and no other term can
contribute to those pair coefficients. The coefficients are
thus constant on components, and the constant term is determined
by evaluation at any missing mask. This bounds the nullity by
$c$. The second inequality counts three distinct pairs per
component.

Summing $m$ over names gives at most $2^{D-1}$, even on
different determining sets, by the disjoint event argument.
Summing $b$ covers all pairs. This proves (2).

There is a refinement when $D$ is even. Let $r$ be the number
of points in the critical triples. Then
$$
                    m\ge 1+b+r-c.                               \tag{4}
$$
From each pair of opposite witnessing faces take the one with
smaller base. Its base has size at most $D/2-2$, so all six
missing vertices have size at most $D/2$. Each selected vertex
of size $D/2$ has an immediate upper neighbor whose complement
is accepted. Its opposite therefore has an accepted immediate
lower neighbor and cannot also be selected. Indeed if $H$ and
its opposite were both selected, the complements of $H+t$
and $\bar H+u$ would both be accepted for some $t,u$. Those
masks are disjoint and leave just $t,u$, contrary to (1).
On the selected masks, at most $m$ in number, use also the
$r$ participating linear monomials. The same restriction argument
gives zero linear coefficients on the witnessing face. Thus
the original coefficient on any participating point is determined
by the pair coefficients, by taking a face using the point.
This proves (4). If $r<D$ the same proof works in either parity
by orienting each face to omit one common unused coordinate.

## Crossing two critical faces

Choose one triple from each component of one name, and one
witnessing face for that triple, counted together with its
opposite. Any two of the chosen faces have at most **one**
common missing pair among their six interior pairs.

Indeed some coordinate lies outside both triples since $D\ge7$.
Orient the faces to agree there. Every shared complementary pair
now gives an actual vertex in the intersection. Two shared
vertices would force a shared direction $a$, and there is at most
one such direction because the triples are in different
components. The intersection is then an edge in direction $a$.
For both ends of the edge to be interior, each triple must have
exactly one of its other two points present on the edge.
Write its lower vertex as $V$, and let $i$ and $j$ be these
present points for the first and second triple respectively.
Let $l$ be the absent point other than $a$ in the second triple.
The first base $V-i$ is accepted, and so is the complement of
the second top $V+a+l$. These are disjoint and leave exactly
$\{i,a,l\}$, giving a critical triple sharing a pair with each
of the original two. This contradicts their different components.

Counting the union consequently gives
$$
                     m\ge 6c-\binom c2 .                         \tag{5}
$$
The six interior vertices really do give six complementary
pairs for one face, since at least one coordinate is fixed.

## Finishing at order seven

Set $D=7$. Then $1\le c\le7$ for the names under consideration,
so (5) yields
$$
              m\ge 6+\tfrac52(c-1).
$$
By (3) the same name covers at most $m+\tfrac25(m-6)$
ordinary pairs.

We need at least five names with critical triples. Indeed choose
any thirteen points. Covering their pairs by four sets of size
at most seven would require every point to occur at least twice,
and at least eleven of them to occur exactly twice, since
$4\cdot7=28$. The two sets containing any point occurring twice
must cover all thirteen, hence have only that point in common.
There are just six choices for the two sets. This also rules
out fewer sets, by padding with empty ones.

Thus the total number of pairs covered, even counting
multiplicity, is at most
$$
         64+\tfrac25(64-5\cdot6)=77.6<78=\binom{13}{2}.
$$
This contradicts the requirement that all pairs be covered.

## Scope of the reduction

The shared price enters through the one missing name per opposite
pair. Only actual identities allow the two faces to be crossed.
For a predicate of arbitrarily high order, (3) still gives a
rank bound, but its probability cost is diluted by $2^{D-1}$.
Also, when only a band of traces is present, a merge can call
for a list outside that band. Neither difficulty is removed by
the argument here.
