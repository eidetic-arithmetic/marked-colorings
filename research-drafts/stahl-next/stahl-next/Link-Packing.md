# Simultaneous contradictions on overlapping links

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For every $24\le n\le27$ there are nine unit marks and exactly $n=n-9+W$ nonstar intersecting families of five-sets with the following properties on a **partial domain**.

* They meet the prescribed demand on every site of the domain.
* For every trimming and every pairing fixing common names, every equal-weight pair has 27 vertex-disjoint triangles with **both** edge colors on every edge in the [switching graph](Link-Conflicts.md#theorem). In particular the opposite alternating walks persist after 26 slot deletions.
* At each single point, even one name supplies a matching of 70 conflicts on that link, hence a vertex cover lower bound of 70.

Here the graph uses just four-sets for which both extensions are in the domain. All conclusions hold simultaneously on the same original families. This refutes an incompatibility based solely on the walks, shared palettes, intersection, nonstar condition and color count. The construction violates full coverage and is not a Stahl counterexample. Nine units at 27 are already excluded for full savings.

## A way to prescribe many links at once

Number points from zero. Take marks $T=\{0,\ldots,8\}$ and $H=\{9,\ldots,13\}$. Retain all sites meeting $H$ with at least two ordinary points. For each name $i$ take an exceptional member $E_i=H$ if $i\notin H$, otherwise $E_i=(H-i)+14$.

Choose ordinary or mixed four-sets $A$ meeting both $H$ and the complement of $T\cup H$, with no triple repeated. The entire collections of five-set extensions of these cores are pairwise disjoint as collections of sites. Hence one can prescribe the palette on every extension independently between cores. On $A+v$ give all names of $A\cap T$, the name $v$, and if $v$ is marked also the least point in $A$ outside $H\cup T$. This gives exactly the demand. On other retained sites give all marked names present and one ordinary point, preferring the least outside $H$ and otherwise the least in $H$.

Every site using $i$ contains $i$ and meets $E_i$. For a hub name used as the extra point the core already contains a different hub. For a hub chosen on an unprescribed site there are at least two hubs. Thus adding $E_i$ itself to family $i$ preserves intersection. The checker verifies empty common intersection for each family.

For pads $a,b$ of equal weight outside $A$, the two prescribed palettes differ precisely by $a$ versus $b$. If neither site receives an exceptional membership, the lone nonconstant slot is forced regardless of trimming. Three disjoint such cores give a triangle in both colors. Red-blue-red and blue-red-blue are the required walks.

## Replay

Run [link_packing.py](link_packing.py) with Python 3 and assertions enabled, once per order. The search uses a seeded shuffle to choose cores greedily and then pack triples. Each witness is checked directly. In particular every site used to certify either kind of conflict contains fewer than four hubs, so none is changed by the exceptional memberships.

| Order | Retained sites | Cores | Equal-weight pairs |
|---:|---:|---:|---:|
|24|30246|251|141|
|25|36996|276|156|
|26|44801|305|172|
|27|53766|343|189|

## Where full coverage intervenes

No site avoiding $H\cup\{14\}$ can receive even one name in any intersecting enlargement, since it misses every $E_i$. More generally take any set $Z$ with at least ten points left outside, and count colors with a member inside $Z$. In a first failure at most $|Z|+e(Z)-1$ colors can have such a member for nonempty $Z$, by applying the smaller-order price off $Z$. Here six ordinary points already witness every name.

Thus even robust overlapping contradictions can be concentrated in a region that fails this elementary restriction elsewhere. What remains open is incompatibility when all complementary restrictions must also be covered. The packing supplies no reduction of the order interval.
