# Which ordinary names may be split or identified?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Recoloring locally

In the [three-column setting](Three-Columns-Anchors.md#a-criterion-with-varying-ranks)
take $k\ge4$ and $p=m-2k+2\ge1$, and suppose a saving exists.
Choose an actual ordinary name $f(U)$ on each ordinary site $U$.
The local comparison and anchored conclusions also apply to
artificial labels $g(U)$ under these hypotheses.

* Every $k+p+1$ points see at most $p+1$ labels.
* On any $k+p$ points seeing at least $p$ labels, occurrences
  of the same actual name have the same label.
* Sites with the same label and **different** actual names
  intersect in at least $p+3$ points.

In particular split each actual name into components, joining
two of its sites whenever their union has size at most $k+p+1$.
One may then freely group components together subject to the
third condition. The resulting labels need not occur in the
actual mixed palettes, so a global bound inherited from the
palette size needs to be checked separately.

Indeed $g$ is proper by the third condition and properness of $f$.
No set of $k+p+1$ points sees two components of the same
actual name, proving the first two conditions in the example.

Consider disjoint ordinary traces $X,Y$ each of size $k-2$
or $k-1$. A label occurring off both traces has a **unique**
actual name among all its witnesses off either trace. A witness
off $X$ and one off $Y$ meet in at most $m-|X|-|Y|\le p+2$
points. Thus the third condition gives the same actual name,
and varying the two witnesses independently proves uniqueness.
When there are at least $p$ common labels their actual names
are distinct, by the second condition applied off either trace,
shrinking that trace to size $k-2$ if needed.

Now use the [comparison of the actual marked columns](Three-Units-All-Ranks.md#comparing-columns).
At a full side and an opposite $(k-2)$-set, $p$ common labels
give $p$ actual common names, so the same bound and the same
formula for each one-mark palette follow. At a tight pair in
the artificial labels the two vectors therefore differ. Keeping
one full side fixed at a fixed anchor fixes the $p$ labels off
that side. It also fixes their actual names by uniqueness on
that same side. Hence the comparison stays fixed. Two disjoint
$(k-2)$-sets with equal lists of size $p+1$ would have $p+1$
distinct actual common names. A tight extension retains $p$ of
these, with the same actual names, so the remaining one occurs
in all three columns at both sides, a contradiction as before.
Every assertion still applies to restricted lists because the
witnesses used are among the same unrestricted ones. These are
all the places where the ordinary labels have to interact with
the actual marked palettes.

## A compulsory long component

Use the Johnson distance $\operatorname{dist}(U,V)=|U\setminus V|$.
Whenever $p\ge2$ and $k\ge p+1$, **one component has diameter
at least $\lfloor k/(p+1)\rfloor$**. This only needs the
first local bound, on the original names.

Indeed put $q=p+1$, $L=\lfloor k/q\rfloor$. Use $qL$ disjoint
pairs of ordinary points, grouped into $q$ ordered blocks of
length $L$, and choose $k-qL$ further fixed points. There is
room since $m\ge2k$. At a lattice point $x$ of $[0,L]^q$
take the first member of each pair except in the first $x_i$
positions of block $i$, where we take the second. Include the
fixed points. On a unit cube these sites have union of size
$k+q$, so they see at most $q$ components.

Triangulate the grid by coordinate order inside each unit cube.
If no component appears on opposite facets, send each component
to a point of the large cube in all facets it meets, and extend
this assignment affinely on the simplices. The result preserves
each facet and hence covers the cube. Indeed on its boundary
the straight homotopy to the identity stays on the boundary, so
the map has degree one relative to the boundary. But every
simplex has image in the convex hull of at most $q$ points,
impossible in dimension $q$. Opposite facets give sites at
distance at least $L$ as claimed.
