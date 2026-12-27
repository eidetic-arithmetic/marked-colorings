# Two free points and implications between palette choices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Repeated compression](Johnson-Losses.md#the-invariant-on-the-middle-layer) ·
[Protecting an odd number of points](Johnson-Medians.md#reduction-to-the-marked-ground-and-one-extra-coordinate) ·
[Thirteen-set theorem](Thirteen-Signs.md)

## The obstruction at even support

On $KG(2k+2,k)$ take demand $d+e(S)$, $1\le d\le k$, for
nonnegative integral point weights of sum $W$. Suppose $W+2d+1$
names suffice, with the weights supported on $2r$ specified
points $M$ and $r\le k$. Suppose also that every antipodal
two-coloring of the $r$-sets of $M$ has a Johnson geodesic
to a complement changing color fewer than $2d+1$ times.

We give a necessary condition on the names. Compress the other
points down to **two** free points $a,b$ as below. For an $r$-set
$T\subset M$, the two palettes above $T$ obtained by adjoining
$a$ or $b$ differ in at most one name. If they differ, record
this name and direct certain exchanges between such sets.

There must be a strongly connected component containing a set
and its complement in $M$. On that component

* consecutive steps of a directed walk exchange four distinct
  points,
* three successive vertices have three distinct recorded names,
* **at least four names** must occur, and there are at least
  **five combinations** of a name with which free point carries it.

In particular these tests apply to **26** prescribed points at
every $k\ge13$, by taking $r=13$. If at most three names can
distinguish the two free points after any chosen compression,
the price is $W+2d+2$. The unrestricted result through
[25 weighted points](Thirteen-Cubes.md#price-at-rank-twelve)
does not require this condition.

## Which palettes have to be selected together

Use [complementary increasing palettes](Cut-Paths.md#an-integer-inequality-on-every-path),
and as necessary [compress triples](Johnson-Losses.md#the-invariant-on-the-middle-layer)
outside $M$, always treating the points of $M$ as protected.
There are initially $2(k+1-r)$ outside points. Each compression
replaces three by one. We need only the two invariants there,
so the case of exactly one compression is included. At the end
the palettes on $(r+1)$-sets are complementary at complements,
and

1. $P(T+a),P(T+b)$ have sizes $d+e(T)$ or $d+e(T)+1$.
2. For every $r$-set $S$ omitting at least one of $a,b$,
   all the palettes extending $S$ have at least $d+e(S)$ names
   in common.

Write $A_T=P(T+a)$, $B_T=P(T+b)$ and $\bar T=M\setminus T$.
Thus $A_{\bar T}=B_T^c$, with complementation of names on the
right. Call the smaller size low, the larger high. At a fixed
$T$ two low palettes agree by 2, and two high ones agree by
complementation. Otherwise the low palette is contained in the
high one. Call $T$ flexible in the latter case, write $x_T$
for the extra name and put $\sigma_T=1$ if $A_T$ is high,
zero otherwise. We have
$$
                  x_{\bar T}=x_T,\qquad \sigma_{\bar T}=\sigma_T.
$$

For adjacent $T,U=T-i+j$, put $w=e_i+e_j$. Comparing
$A_T,A_U$, property 2 at $(T-i)+a$ and its counterpart on
complementary sets give
$$
 \#\text{losses}\le e_i+z,\qquad
 \#\text{gains}\le e_j+1-z,
$$
where $z$ is 1 for high at the start, 0 for low. Moreover
the losses belong to one fixed list for departure $i$,
and the gains to one fixed list for arrival $j$, by those
same common intersections. At distance $w+1$ both lists
are used in full. The same holds for the $B$ comparison.
Palettes of the same size type have Hamming distance at
most $w$ by the intersection or its complementary version.

Choose $A_T$ or $B_T$ at every $T$, making opposite choices
at $T,\bar T$. The chosen palettes are complementary. To apply
the geodesic hypothesis it suffices that on every exchange their
distance is at most $w$ plus the change of size type. Indeed
summing along the resulting geodesic gives strictly less than
$W+2d+1$, impossible for complementary palettes.

## The implication graph

Only a comparison $A_T,B_U$ with both vertices flexible can
fail. When the two size types differ this distance is at most
$w+1$. Indeed $A_T,A_U$ are then of the same type and the last
switch costs one. For equal types the distance is at most $w+2$
and has the parity of $w$. Draw the arc
$$
          T\longrightarrow U
   \quad\Longleftrightarrow\quad
          D(A_T,B_U)=w+2
$$
on adjacent flexible vertices, where $D$ is Hamming distance.
This arc requires the choice of $A_T$ to imply that of $A_U$.
The arc $\bar U\to\bar T$ is present as well. Satisfying all
arcs with opposite choices on complements would give the
impossible system above.

Consequently some strong component contains $T$ and $\bar T$.
Indeed otherwise order the strong components topologically,
and choose $A$ precisely when the component comes later than
its complement. This respects all implications since arcs
reverse under complementation. The component containing both
$T,\bar T$ is itself closed under complementation.

## What a directed walk spends

On $T\to U$ the signs $\sigma_T,\sigma_U$ are opposite and
both horizontal comparisons are full, since going through
either $A_U$ or $B_T$ uses the whole budget $w+2$.
The labels $x_T,x_U$ are distinct. Indeed if the extra names
were equal, $A_T,B_U$ would agree on that name, whereas a
route through $B_T$ would have to change it once without
changing it back.

More precisely, on each of these two routes the vertical
switch uses a name that cannot change in the horizontal step.
On the $A$ comparison, $x_T$ changes and $x_U$ stays fixed.
On the $B$ comparison, $x_U$ changes and $x_T$ stays fixed.
Thus in both palettes at $U$ the reading of $x_T$ is
$1-\sigma_T=\sigma_U$. In both palettes at $T$ the reading
of $x_U$ is $\sigma_U=1-\sigma_T$.

Consider $V\to T\to U$. In the palettes at $T$, $x_V$ reads
$\sigma_T$ and $x_U$ reads $1-\sigma_T$, so the three names
are distinct. Comparing from $T$ to both its neighbors, $x_T$
changes on the $A$ side only towards $U$, and on the $B$ side
only towards $V$. At $T$ one comparison uses $x_T$ as a loss
and the other as a gain. Because all four steps are full, the
departures from $T$ must differ, and so must the arrivals.
This proves the two-step assertion.

## Reversing the names

In the complementary strong component, form a finite graph on
the recorded names, joining two names if they occur consecutively
on some arc. Also do this with the more informative labels
$(x_T,\sigma_T)$, obtaining a bipartite graph. In either graph
a directed walk projects to a walk without immediate reversals,
by the three-name assertion. Every vertex has at least two
neighbors. Moreover **each used edge is traversed in both
directions** by projections of arcs in the component, since
complementation preserves the labels and reverses arcs.

Neither graph can be a single cycle. In a cycle a walk without
immediate reversals must continue in one direction. Yet one
can follow an arc, travel in the strong component to the start
of its reversed complementary arc, and follow that arc too.
Both graphs are connected. The first therefore has at least
four vertices, since the only connected simple graph of minimum
degree two on at most three vertices is a triangle. The second
has at least five, since on at most four vertices the only such
bipartite graph is a four-cycle.

In fact each graph has **at least two independent cycles**.
The argument also works if one first identifies names, provided
that no three consecutive vertices on a directed walk acquire
a repeated label.

## Why choosing a majority on a triple is insufficient by itself

One could try to introduce a third point $c$ from $M$ and use
the majority of the colors at $T+a,T+b,T+c$ for sets $T$ omitting
$c$. The available majority choices among $a,b$ at consecutive
sets can be disjoint. For example the triples in order $a,b,c$
could be $(1,0,1)$ and $(0,1,1)$. If one uses only the two
horizontal steps and the switches between $a,b$, either route
changing the free point spends two changes while the majority
stays fixed. The common choice $c$ can carry positive weight.
The implication graph pinpoints when both routes also cost the
extra two in Hamming distance.
