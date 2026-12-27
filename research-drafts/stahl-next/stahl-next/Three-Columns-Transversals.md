# Using only the transversals of a perfect matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A two-name obstruction with arbitrarily many forbidden pairs

Let $k\ge4$, $m=n-3\ge2k$, $p=m-2k+2$. Give three
designated marks arbitrary nonnegative integer weights of sum
$W$. Suppose $p+2+W$ names suffice for demand $1+e(S)$ with
disjoint palettes on disjoint $k$-sets.

Pair any $2k$ ordinary points, and let $C$ be any $p$ names.
An ordinary set sees a name off it if some ordinary site
disjoint from it has that name. The following two conditions
cannot hold together.

1. The transversals choosing one point of each pair can
   all be supplied from two fixed names in $C$.
2. Off every partial transversal of $k-1$ pairs one sees
   all the other $p-2$ names of $C$.

The second condition is automatic, for example, if for
each of the remaining $p-2$ ordinary points there is a
distinct one of the other names present on all sites
obtained by appending that point to a partial transversal.
In fact we need condition 2 only on the edges where the
chosen name changes.

## A connected collection of changes

The transversals form a $k$-cube with complementation as
antipode. Choose one of the two names at each transversal
and call the resulting binary function $f$. Then
$f(-x)=1-f(x)$ by disjointness. Call an edge a change if
its endpoints differ in value. Join any two changes on a
common square.

Some component of changes contains an edge and its antipode.
Otherwise choose one of each pair of antipodal components.
The indicator of the chosen edges sums to zero modulo two
around each square. Indeed all changes there belong to the
same component and there are evenly many. Thus it is the
edge difference of a binary vertex function $h$, by summing
along paths from a root. Path independence follows since
any closed walk reduces by swapping successive distinct
coordinate steps and canceling repeated steps. The edge
differences of $h(x)+h(-x)$ now agree with those of $f(x)$
modulo two. These functions differ by a constant, impossible
since the former is antipodally invariant.

## Keeping the two marked vectors fixed

Write $X(E)$ for the common $(k-1)$-set of the endpoints
of an edge $E$. At a change $E$ the disjoint sets
$X(E),X(-E)$ each see all $p$ names off them. Indeed both
names of the transversals are witnessed at the endpoints
of the opposite edge. Write $V(X)$ for the vector of the
three palettes on $X+i$ at the marks, trimmed to their
demands. At a change we have
$$
                   V(X(E))\ne V(X(-E)).
$$
Equality would force the three entries to be disjoint,
by comparison across the two sides at different marks.
They would need $W+3$ names outside $C$, where only $W+2$
exist.

Yet if $E,F$ are changes on a common square, $X(-E)$
and $X(-F)$ share a $(k-2)$-set $T$. For each mark $i$
let $K_i(T)$ be the complement of the palette on $T$
with the other two marks. Both $V_i(X(E))$ and $V_i(X(F))$
are contained in $K_i(T)\setminus C$. Since $C\subseteq
K_i(T)$ and $|K_i(T)|\le p+1+w_i$, both entries equal this
difference by the [marked comparison](Three-Units-All-Ranks.md#comparing-columns).
Thus $V(X(E))$ is constant along a component of changes.
The component meeting its antipode contradicts the inequality.

## Why an odd cycle of visible sets would be stronger

The two conditions alone on a partial ordinary coloring
need not give an odd cycle of disjoint $(k-1)$-sets off
which the same $p$ names are visible. To see this, color
all ordinary sites containing one of the remaining $p-2$
points by the first such point in a fixed ordering. Color
transversals by their choice on the first pair. Leave the
other sites uncolored. This is proper and satisfies both
conditions.

To see every name off a $(k-1)$-set, that set must avoid
the remaining $p-2$ points and the first pair. It may not
contain any whole pair. Hence it chooses one point of
every pair except the first. All such sets work, and each
has just one neighbor in their disjointness graph.
The proof uses simultaneous changes of both sides to
compare different edges of this matching.
