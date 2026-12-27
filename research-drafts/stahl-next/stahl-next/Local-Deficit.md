# Every marked saving forces a deficit at distance one or two

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Signed intervals](Signed-Intervals.md#separation-by-the-departing-and-arriving-points) ·
[Johnson walk reduction](Johnson-Descent.md#a-tree-on-the-clean-vertices)

## The local obstruction

On $KG(2n,n-1)$ suppose there is a saving at demand $1+e(C)$,
using $W+3$ names with nonnegative integral point weights of
sum $W$. Equalize the weights to $s$ by adding stars. Take any
[monotone complementary extension](Cut-Paths.md#an-integer-inequality-on-every-path)
$P$ of the resulting $2sn+3$ names. Write $D$ for symmetric
difference of palettes and $d$ for Johnson distance on the
$n$-sets. Then at least one of these must occur.

* Some exchange has $D\le2s-1$.
* Two disjoint exchanges from one vertex, each with $D=2s$,
  have at least one changed name in common. Their other ends
  have $d=2$ and $D\le4s-2$.

In particular the bounds $2sd\le D\le 2sd+3$ cannot hold
throughout. Before equalization the same deficits hold relative
to the sum of the original point weights on the symmetric
difference. For the second alternative the common changed
name is original, since a star cannot change on two disjoint
exchanges.

We use only the following data. The middle palettes are
complementary. At $X$, put $a=z(X)=|P(X)|-sn-1$. There are
lists of possible losses and gains
$$
       D_i=P(X)\setminus P(X-i),\qquad
       G_j=P(X+j)\setminus P(X)
$$
of sizes at most $s+a$ and $s+1-a$, respectively. Losses on
$X\to X-i+j$ are contained in $D_i$ and gains in $G_j$.
These facts follow from the demands one level below and
complementation one level above. In particular each exchange
has distance at most $2s+1$. We can suppose $n\ge3$, since
otherwise a shortest path to a complement already costs less
than the total number of names.

Suppose neither alternative occurs. Call edges of length $2s$
short and those of length $2s+1$ full.

## Only two offsets

If a neighbor has offset $b$, the gains minus the losses
equal $b-a$. A full step uses both capacities and has
$a+b=1$. A short step misses one unit on exactly one side
and has $a+b=0$ or $2$.

Suppose $a\ge2$. Every neighbor has nonpositive offset and
belongs to an adjacent pair of neighbors. Their sum must be
nonnegative, so every neighbor has offset zero and $a=2$.
All the steps from $X$ are short with $s-1$ gains, thus
using $G_j$ in full, and loss sets $B_{ij}\subseteq D_i$
of size $s+1$.

Fix distinct departures $i,l$. For a common arrival $j$ the
two neighbors have identical gains and are adjacent, so
$|B_{ij}\cap B_{lj}|=1$ by their even distance $2s$.
Call the common name $c_j$. For $k\ne j$ the sets
$B_{ij}$ and $B_{lk}$ are disjoint by the assumed absence
of the second alternative. Thus the $n$ names $c_j$ are
distinct and each $B_{ij}$ misses the $n-1$ others from
$D_i$. This contradicts $|D_i|\le s+2$. Complementation
excludes negative offsets as well. Call the two remaining
offsets zero and one low and high, respectively.

## An absent name on each high component

At a high $X$ the gain on every exchange is exactly $s$,
since the other end is low or high. Thus every $G_j$ has
size $s$ and occurs in full for every departure.

These $n$ gain sets are disjoint. Indeed take arrivals
$j\ne k$. If there is a full step for one, use its departure
$i$ for both. The two loss sets differ by at most one element,
since one is the whole list $D_i$ and the other omits at most
one. An overlap of gains would make the two neighbors have
distance at most $1+2s-2$, impossible. If neither arrival has
a full step, take two distinct departures and use the assumption
on disjoint short steps.

There are $sn+1$ names absent at $X$. Consequently there is
exactly one name $M(X)$ absent at $X$ and **all its neighbors**.
This name stays fixed along high-high edges. Indeed for such
an edge $X,Y=X-i+j$, every arrival at $Y$ can be made to
$X$ or to a common neighbor of $X,Y$. For arrival $i$ go
back to $X$. For another arrival $k$ use $X-i+k$. Thus
$M(X)$ is absent at $Y$ and misses all of its gain lists,
so equals $M(Y)$.

By complementation a low vertex $Y$ has the name
$R(Y)=M(Y^c)$ present throughout its closed neighborhood,
constant on its low component. In particular an edge from
a high component to a low component requires **different**
names on these components.

## The component tree

Contract the connected components of each color, retaining
one edge for adjacency between components. This connected
bipartite graph is a tree. Indeed each triangle of the original
Johnson graph reduces to a trivial walk after contraction.
Every closed walk reduces using triangles and reversals.
For a direct verification, order the vertices by distance
from a fixed root with arbitrary tie breaking. At a vertex
other than the root, the closer neighbors form a nonempty
rectangle of exchanges, with departure outside the root and
arrival inside it. They are connected by single changes of
departure or arrival. Each same-distance neighbor shares a
departure or arrival with this rectangle. Thus the earlier
neighbors are connected, and each passage through the latest
vertex of a closed walk can be replaced by an earlier-neighbor
path using triangles. Iteration reduces the walk to a point.
Any cycle in the contracted graph would lift to a closed walk
by connecting the chosen edges within each component, which
is impossible.

Complementation exchanges the colors and acts by an involution
on the finite tree. Removing leaves until one vertex or edge
remains, the single vertex is impossible because colors switch.
The last edge joins two complementary components. Their names
are identical by the definition of $R$, a contradiction.
