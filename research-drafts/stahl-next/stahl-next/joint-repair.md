# Simultaneous repair at several units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

On $k$-sets with $k\ge2$ take intersecting classes and a set $I$ of unit
marks to be erased. For each $i\in I$ erase a distinct class
$F_i$. Assume that for some $(k-1)$-set $Q_i$ outside $I$,

* $F_i$ contains $Q_i+i$,
* every member of $F_i$ off $i$ extends $Q_i$.

The $Q_i$ may repeat. Fix a set $T$ of retained marks disjoint
from $I$ and every $Q_i$. Call all points outside $T$ ordinary
after the erasure. Demand falls by $|D\cap I|$ at each site $D$.
At every $Q_i+y$ with $y\notin T$ the resulting
demand is one. Assume the original demands at all sites are
met, and the demand at
$$
                         Q_i-u+i+j
$$
is at least three when $u\in Q_i$ and $Q_i=Q_j$, $i\ne j$.
The applications use additive marks. Require only the specified
demands, which may be zero at unrelated sites.

There is a repair after these erasures with the following
properties. All ordinary sites $Q_i+y$ have a name. Fix one
chosen name on each of the sites $Q_i+i$ as in the construction.
The only possible new losses are at $Q+t$ with $Q$ among the
$Q_i$ and $t\in T$. Write $\delta$ for any positive shortfall
at such a site, measured against its original demand. There is
a nonempty $J\subseteq\{i:Q_i=Q\}$ such that

1. the chosen name on $Q+i$ belongs to the remaining palette
   at $Q+t$ for every $i\in J$,
2. every site $D$ **disjoint from $Q+t$, containing $J$ and
   meeting $T$**, has at least $\delta$ names extra relative
   to its new demand.

The second conclusion uses a different site for each comparison.
No common choice of $\delta$ extra names at those sites is needed.

## Choosing the names

Group the centers with the same $Q$. Draw an arc $i\to j$ in
this group if $i\ne j$ and $F_i$ contains $Q+j$. Partition each
group into parts as follows.

* Start a part at each vertex with no incoming arc. Grow these
  parts by adjoining vertices reachable along arcs, never
  assigning a vertex twice. Grow until no arc leaves the assigned
  vertices.
* If any vertex remains, the remaining graph has minimum
  indegree at least one. Start a further part at a directed cycle,
  and grow until no arc leaves the assigned vertices. Repeat.

For a part started at $i$ alone choose a surviving name $c$
from the site $Q+i$. Originally at least two names occur there,
and only $F_i$ among the erased names can occur. Indeed an
erased class from another group would need its own whole
$(k-1)$-set there off its center.

For a part started at a cycle take two consecutive vertices
$i,j$ of the cycle. Choose a surviving name $c$ at $Q-u+i+j$
with any $u\in Q$. Only $F_i,F_j$ among the erased names can
occur there, so the demand of three suffices.

In either case the original site for $c$ uses just points of
$Q$ and one or two starting vertices of the part. Every vertex
of the part can be reached inside it from **each** of the
starting vertices used in this choice.

## Transferring the exceptions

Give $c$ every $Q+y$ in any $F_i$ of its part, including $Q+i$
itself. At $Q+i$ for each $i$ choose this $c$ as ordinary name.
Drop every old use of $c$ disjoint from an addition. If the same
name is used in different parts, the additions intersect. Indeed
their original sites for $c$ met, and the starting vertices
belong to disjoint parts outside all the $(k-1)$-sets. Thus
the two traces meet.

Consider a drop at $D$ caused by adding $Q+y$ from $F_i$.
Then $D$ avoids $Q$ and contains a starting vertex of the
part, by the original choice of $c$. Follow an internal
directed path to $i$. If it leaves $D$ at an arc $v\to w$,
then $D$ misses $Q+w$ so $D\notin F_v$. Otherwise $i\in D$
and $D\notin F_i$. This gives **one erased unit in the part
whose own class was absent**. There is at most one drop to
pay per part at $D$, since the part chose just one name.

Thus except for erased memberships off their centers the
unit reductions pay all losses. These exceptional memberships
are confined to the $Q+y$. Each such affected site receives
a name by construction, enough unless $y\in T$.

## Extra names opposite a shortfall

At $Q+t$ let $b$ count the erased memberships. These come only
from the group at $Q$. No drop is possible there, since a drop
needs a starting vertex. Let $d$ count the distinct genuinely
new names added there. We have $b-d\ge\delta$.

Take for $J$ the union of all parts containing any of the $b$
centers. Their chosen names all occur on $Q+t$. If $D$ in
the second conclusion contains $J$, all $b$ units at those
centers are available in excess, since their classes serve
$Q+t$ and hence miss $D$. Moreover **at most $d$ drops**
can be charged to parts in $J$ together. Their chosen names
already present on $Q+t$ could not have served $D$, and any
one new name costs at most one drop there. All other drops
can be paid from the other parts as before. No erased
membership off its center occurs on $D$, since it meets both
$I$ and $T$ while the traces $Q_i$ avoid both. This proves
the asserted extra demand.
