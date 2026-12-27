# A subcubic planar transfer at nine quarters

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Let $G$ be a nonempty graph of maximum degree at most four. There
is a graph $H$ on $12|V(G)|$ vertices of maximum degree at most
three, girth at least eight, and odd girth at least nine. The
construction preserves planarity and connectivity. It works
simultaneously for **every spanning subgraph** of $G$, including
one edge deletion. Delete exactly the corresponding edges of $H$.
Writing $c=\chi_f(G)$ and $c'=\chi_f(H)$, we have
$$
 \max\left(\frac94,\frac{12c}{5c+1}\right)
 \le c'\le \max\left(\frac94,\frac{3c}{c+1}\right).
$$
Thus $c'=9/4$ exactly for $c\le3$, and $\chi_f$ increases beyond $9/4$
on the very same edge that raised the input value beyond three.
The two bounds agree at three. A claim of equality away from three
would require more, since two readings of one signal may disagree
when the coloring has slack.

In particular, on **subcubic planar graphs of girth at least eight**
the largest denominator has logarithm $\Theta(N\log N)$ and the
least positive increase caused by adding one edge is
$\exp(-\Theta(N\log N))$, with the same restrictions after the
addition. This answers the degree-three and triangle-free planar
questions together. Degree two cannot have this growth. The
construction and proof below are elementary once given the planar
degree-four result at base three.

## The replacement

Use the graph of three internally disjoint paths of lengths $4,4,5$
between two hubs $P,Q$. The four ports are shown on the outside.
The middle path has four internal vertices.

~~~
           L0 --- M0 --- R0
          /                \
         P --o--o--o--o----- Q
          \                /
           L1 --- M1 --- R1
~~~

Use one copy per input vertex and connect distinct ports for the
incidences of each edge. The four ports are an independent set of
vertices of degree two. In a plane drawing take the incidences in
cyclic order. The outside cycle has length eight and the other
two cycles have length nine. A cycle using external edges projects
to a closed trail with at least three edges, since the graph is
simple and each edge occurs only once. Between successive external
edges it uses at least two internal edges. Thus it has length at
least nine.

## Soundness

Let a coloring of $H$ have fold $k$ and palette size $m$, and put
$\delta=m-2k$. The nine-cycle gives $k\le4\delta$. Along the
five-edge path the hubs have overlap at most $2\delta$. Thus the
exterior of the two hubs has size at most $3\delta$. Each set
$Z_i=L_i\cap R_i$ has size at least $k-\delta$ by the two-edge
walk through $M_i$, and lies in this exterior. Hence the four ports
share at least
$$
            |Z_0\cap Z_1|\ge 2k-5\delta=12k-5m
$$
symbols. Take that many in each block if positive. The result is
a coloring of $G$, since each conflict edge joins two of its ports.
Apply this to a tight fold of $H$ to get $c(12-5c')\le c'$.
If the coefficient is nonpositive the inequality is immediate.

## Exact four-port criterion

At $m=2k+\delta$, four $k$-sets extend across the block if and
only if each consecutive pair around the outside covers at most
$k+\delta$ symbols, and
$$
  |(L_0\cup L_1)\cap(R_0\cup R_1)|\le3\delta.
$$
The first condition supplies space at the four intervening
vertices. The second is necessary by the bound on the exterior of
the hubs. It is sufficient because the two candidate sets for
the hubs have size at least $k$ and their union has size at least
$2k-2\delta$. Choose the private parts first. The resulting lists
overlap in at most $2\delta$, exactly what the five-edge path allows.
Thus these five inequalities are the complete local test, including
away from the threshold.

## Completeness

For a fold $s$ of $G$ on $n\ge3s$ symbols we construct a fold
$k=n+s$ of $H$ on $m=3n$ symbols. Thus
$\delta=n-2s$ and $k-\delta=3s$. Write $X_v$ for the old
$s$-set at $v$. Use three copies of each symbol.

Give the two left ports at a vertex a common label in $\{0,1,2\}$.
The edges requiring different such labels are those meeting left
ports at both ends. These form a graph of maximum degree two and
can be colored with three labels. A right port can use either
remaining label at its vertex. Extend the labeling one external
edge at a time. If one end is already labeled the other still has
a choice, and if neither is labeled choose either end first.
Each port is used at most once. Thus opposite sides always take
distinct labels, and external edges also take distinct labels.

Give each port at $v$ all copies of $X_v$. At an edge $vw$, add
the copy bearing that port's label of each symbol outside
$X_v\cup X_w$. At an unused port add that copy of any $\delta$
symbols outside $X_v$. This realizes every external edge.
On each length-four branch the two ports cover at most
$k+\delta$ symbols between them, so one can fill $M_i$.

Finally, remove the two left lists from the palette to get the
candidate set for $P$, and similarly for $Q$. Each candidate set
has size at least
$$
                3n-3s-2\delta=k .
$$
The two candidates together contain the $3(n-s)$ symbols outside
the three copies of $X_v$, since opposite sides take their extra
symbols in distinct labels. This is at least $2k-2\delta$ precisely
when $n\ge3s$. Choose a $k$-set from each with overlap at most
$2\delta$ by taking the private parts first. A five-edge path
extends these two lists by the walk test. This proves the lift.
For $c\le3$ pad a tight fold to $3s$. Otherwise the ratio of the
lift is $3c/(c+1)$.

## Consequence and exact signal

At weight $9/4$ both intermediate inequalities in the soundness
proof are tight. The two readings agree and the resulting signal
has size $3k/4$ in a $k$-fold coloring. Conversely the lift from
base three keeps the three copies of the original lists at this
signal. This factor of three is the smallest integer uniform replication
that works at every fold. A signal of size $s$ must become a
multiple of three, already forcing the factor when $s=1$.
Thus arbitrary integral data of a degree-four graph at
three survive at a constant dilation, read at intersections.

If $G$ and $G+e$ are plane of degree at most four, with values
$3$ and $3+\epsilon$ respectively, the new edge increases the
value from $9/4$ by an amount in
$$
  \left[\frac{3\epsilon}{4(16+5\epsilon)},
        \frac{3\epsilon}{4(4+\epsilon)}\right].
$$
A rational strictly larger than $9/4$ with denominator $d$ differs
by at least $1/(4d)$. Apply the planar construction with
$\epsilon\le\exp(-\Omega(N\log N))$, and pad by isolated vertices
for intermediate orders. For maximum degree two a component is a
path or cycle (or an isolated vertex), so the denominator is at
most linear, also by the treewidth-two theorem.

## Two-edge cuts and vertex connectivity

The sharp growth above still holds if both graphs must remain
connected after **any one vertex deletion**. Two ingredients
remove all isolated vertices and keep the exact order.

First, there is a useful cut formula at every price. Suppose two
graphs have prescribed folds of size $s$ on $n=2s+\delta$ symbols.
Put two edges between them. The two ends on either side may
coincide. Let $z$ and $w$ be the respective overlaps of the ends
on the two sides. There is a relative permutation of the palettes
realizing the cut precisely when
$$
                        |z-w|\le\delta.
$$
Indeed, write $A,B$ on one side and $C,D$ on the other, with
edges $AC,BD$. The common part of either pair must fit outside
the union of the other. Conversely set $h=\max(z,w)$. Take $C$
to consist of $s-h$ symbols of $B\setminus A$ and $h$ symbols
outside $A\cup B$. These counts fit by $h\le\delta+z$.
Now $|C\setminus B|=h$. Take $D$ using $w$ symbols there and
$s-w$ outside $B\cup C$, possible by $h\le\delta+w$.
The ordered pair so constructed has the required overlap, hence
is obtained by a permutation. This is an exact composition law
for the two-mark spectra even if either side has arbitrary width.

At and above three the inequality is automatic. Take a smallest
induced subgraph of the graph after the switch with value above
three. It contains both ends of the switch. Every nontrivial cut
has at least three edges. Otherwise each side admits a coloring
at three, and after passing to a common fold the cut formula glues
them at three. This even handles one or zero crossing edges by
repeating or padding the constraints. Thus before the switch
every cut still has at least two edges. The upper bound on the
excess survives restriction, and the value before the switch is
at most three, just what the transfer needs. For either setting
each block remains connected after any one vertex deletion in
the replacement. That deletion also removes at most one external
edge. Hence the full graph remains connected.

Second, reserve at least twelve vertices when budgeting for the
transfer. Put all remaining vertices on a new path between two
successive internal vertices of the central five-edge path of
one block. Keep the old edge. Its endpoints have spare degree.
This preserves the girth and both connectivity conditions. To
draw the new path, first move the midpoint of the old edge a
sufficiently small distance off the line, avoiding the lines of
the incident edges. Each half of the old edge avoids every old
edge nonincident to its own endpoint. The positive distances to
those edges persist under the perturbation. Subdivide one of
the two new segments to the required length. Finally, the path
retracts onto the old graph. Odd lengths use backtracking on
the old edge. Even lengths start with the other eight edges of
a nine-cycle through it, and then use backtracking. This works
for both settings on the same vertices. It even preserves all
the old marked palette data at every fold.

Specifically let $C$ be the constant in the planar Walsh
construction. For $N\ge12((4C)^2+1)$ use initial order
$m=\lfloor N/12\rfloor-1$. We have $N\le24m$ and $N\le m^2$.
Writing $R=N\log N/(384C)$, the old rise is at most $e^{-R}$.
Four times the new rise is at most $e^{-R}$, so the logarithm
of every denominator after the switch is at least $R$.
