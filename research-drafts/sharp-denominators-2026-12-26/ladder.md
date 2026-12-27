# Planar graphs of arbitrary girth at degree three

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Fix an integer $D\ge1$. Set $t=2D+1$, $r=3D+1$, $b=2+1/r$.
Replace each vertex of a nonempty graph $G$ of maximum degree
four by a ladder. There are $6D+1$ rungs, numbered from zero. The
even rungs are paths of length $2D$, the odd rungs paths of
length $4D+1$. Consecutive rungs are joined by single edges at
corresponding ends. Use the four corners of the ladder for the
four incidences, one edge per original edge, in cyclic order in
the plane. The result $H$ has $(9D+1)(2D+1)$ vertices per old
vertex, maximum degree three, girth at least $4D+4$, and odd girth
$6D+3$. Both the vertex replacement and the drawing work for
every spanning subgraph, including any single switch.

The critical relation is
$$
 \chi_f(H)=b \quad\Longleftrightarrow\quad \chi_f(G)\le3 .
$$
Moreover a rise from at most three to $3+\epsilon$ incurs a
strictly positive rise from $b$ of at most
$$
   \frac{t\epsilon}{r(r+D\epsilon)} .
$$
Thus **for every prescribed girth, even on 2-connected planar
graphs of maximum degree three**, the logarithm of the largest
denominator has order $N\log N$, and the least positive increase
under one edge addition is $\exp(-\Theta(N\log N))$. Both
settings meet all three restrictions. The base tends to two.

## The invariant

At fold $k$ with palette $2k+\delta$, the intersection of the
ends of any short rung has size at least $k-D\delta$. Each such
intersection is contained in the exterior of the ends of every
adjacent long rung. That exterior has size at most
$(2D+1)\delta$, by the odd walk bound. Hence $k\le r\delta$.
At equality, all the short intersections and long exteriors in a
ladder are **one and the same set**, of size $t\delta$.
Since the palette size is $3t\delta$ and every corner carries
this set, the signal is a coloring of $G$ at three. A tight
fractional optimum has an integral multiple, proving soundness.

The propagation also controls slack. Write $e=r\delta-k$.
Crossing one long rung can lose at most $e$ symbols of the preceding
intersection, as their union fits in the same exterior. The two end
intersections therefore have at least $k-D\delta-3De$ symbols in
common. Taking this many per ladder gives a fold of $G$ if positive.
More explicitly, write $c=\chi_f(G)$ and $A=D(9D+4)=r^2-t$.
The number read back is at least $rk-A\delta$, so
$c(rk-A\delta)\le 2k+\delta$ even when the coefficient is nonpositive.
Consequently the two bounds are
$$
 \max\left(b,2+\frac{rc-2}{Ac+1}\right)\le\chi_f(H)\le
 \max\left(b,\frac{tc}{Dc+1}\right).
$$
When $c=3+\epsilon$ with $\epsilon>0$, the lower estimate for
the rise is $t\epsilon/(r(Ac+1))$.

## The exchange

Here is the ingredient allowing a long ladder to do something
that simply stretching the three paths of the [small block](theta.md)
cannot guarantee. Fix a set $S$ of size $k-D\delta$, where
$k\le r\delta$. In the complement of $S$ use states $(X,Y)$
of disjoint sets of size $D\delta$ each. Write $S\cup X,S\cup Y$
at the two ends of a short rung. These lists extend by the even
walk bound. A step changes one set by exchanging at most $\delta$
symbols, remaining disjoint from the other set.

Every step can be carried out across one long rung. Indeed, the
two ends of the long rung must avoid the two successive lists on
their respective rails. The candidate palettes each have size at
least $k$ and together cover the entire complement of $S$, since
no symbol of the changing set occurs in the fixed set. The
complement has size $k+(D+1)\delta\ge2k-2D\delta$.
Choose two $k$-subsets with overlap at most $2D\delta$ by taking
private symbols first. The odd walk bound fills the long rung.

Any two states can be joined in exactly $3D$ steps. To reach a
target $(X',Y')$, mark up to $\delta$ missing elements of $X'$
at a time. Free the marked elements in $Y$ by swapping them for
unused, unmarked symbols. This is possible even with only $\delta$
spare symbols, since every marked symbol already in $Y$ leaves
one more unused symbol unmarked. Next put the marked elements
into $X$, discarding only elements outside $X'$. After $D$ pairs
of steps, $X=X'$. Now exchange $Y$ for $Y'$ in $D$ steps. Empty
steps are allowed. This proves freedom to prescribe the two end
states independently at the same signal.

## The lift

Take an $s$-fold coloring of $G$ on $n\ge3s$ symbols, padding if
necessary. Make $t$ labeled copies of each symbol. Put
$$
 \delta=n-2s,\qquad k=ts+D\delta=s+Dn,\qquad 2k+\delta=tn .
$$
Then $r\delta-k=t(\delta-s)\ge0$. At each ladder take $S$ to be
all copies of its old list.

Pair the two corners on each end rung. These pairs form one matching,
and the external edges form a second matching. Their union is
bipartite, since any cycle alternates. Use two disjoint sets of $D$
labels, one for each part. At a corner on an external edge take
all copies in its label set of the $\delta$ symbols outside the two
old lists. At a spare corner choose any $\delta$ symbols outside its
old list. These are the extra $D\delta$ symbols. They are disjoint
across each pair, so both end states are valid. They are disjoint
across each external edge and miss both signals. The exchange fills
the ladders, giving price $tn/(s+Dn)$. In particular the lift at
three realizes **every prescribed coloring of the old graph** on
the signals after $t$ copies, the least uniform replication allowed
by the signal size. At $n/s=3+\epsilon$ subtract $b$ to obtain
the claimed bound.

## Geometry and order

Draw the rails along opposite sides of the small convex
quadrilateral of ports, using equal parameter increments on both
sides. Draw each rung straight between the rails and subdivide.
The chords are disjoint by convexity. The same clipped-edge
argument as for the three-path construction works outside the
quadrilaterals. Removing any single vertex leaves the ladder
connected, since the outer cycle survives as a connected path
or cycle and every remaining interior vertex can reach it.

A cycle inside a ladder uses at least two complete rungs. Two
short rungs need at least four rail edges, and a short and a
long need at least two. An odd cycle needs at least one long
rung, by parity along the rails. Consecutive rungs attain
$6D+3$. A cycle using external edges projects to a closed trail
of at least three edges in the old simple graph. Each passage
between different corners uses at least $2D$ edges.

For the asymptotic result start with the same minimal induced
subgraph as in the [two-edge cut proof](theta.md#two-edge-cuts-and-vertex-connectivity).
Both switches have no bridge, so the new graph survives any vertex
deletion. Budget one ladder of spare vertices. Put all spare
vertices on an ear parallel to any edge between two internal
vertices of a long rung. As before, the existing edge handles odd
lengths and the other $6D+2$ edges of the adjacent face handle
even lengths, giving a retraction in both settings. In particular,
if the planar construction at three has constant $C$ and
$M=(9D+1)(2D+1)$, starting at order
$m=\lfloor N/M\rfloor-1$ gives an excess at most
$$
 \frac{t}{r^2}\exp\left(-\frac{m\log m}{8C}\right)
$$
for $m\ge (4C)^2$. The new denominator is at least the reciprocal
of $r$ times this upper bound, since the starting denominator is
$r$. Thus one also obtains a uniform growing-girth lower bound of
order $(N/D^2)\log(N/D^2)$ on the logarithm.

## Exact extension on the original symbols

There is a stronger converse. No copying is required beyond the
numerical divisibility condition. Even with slack we can prescribe
the common intersection exactly. Let $m=2k+\delta$. Given lists
$S_v$ of any one size $\sigma$ on the original $m$ symbols,
there is a fold of $H$ with **every short intersection at $v$
equal to $S_v$** precisely when
$$
 k-D\delta\le\sigma\le\min(k,t\delta)
 \qquad\text{and}\qquad
 S_v\cap S_w=\varnothing\quad(vw\in E(G)).
$$
This includes empty signals. Necessity is the invariant. For
sufficiency put $a=k-\sigma\le D\delta$. Use states with $a$ extras
on each side. The same $3D$ exchanges suffice, since there are
at most $D$ batches of size at most $\delta$ per side. The
candidate palettes for a long rung have union of size
$m-\sigma\ge 2k-2D\delta$. This was the only use of the precise
signal size in filling a long rung.

The two matchings on the corners form an even graph of paths and
cycles. At an incident corner of $v$ on $vw$ the available
symbols are those outside $S_v\cup S_w$, exactly $2a+\delta$.
At a spare corner only $S_v$ is excluded. We need $a$ symbols
from each list, disjoint along both matchings. Here is a direct
argument which also works when the available sets are arbitrary
and have size at least $2a$.

Orient one matching from black to white and the other from white
to black using a bipartition. Every vertex has at most one
outneighbor. For each symbol consider the induced digraph on
the unsatisfied vertices whose lists contain it. Select an
independent set such that every unselected vertex has an outgoing
edge to the set. To see that this is possible, let $B(Y)$ be the
black vertices with no outgoing edge to a set $Y$ of white
vertices, and define $W(X)$ symmetrically. The map $B\circ W$
is increasing. Starting from the empty set and iterating gives
a fixed point $X$. Select $X\cup W(X)$. Give this symbol to
all selected vertices. Any vertex still unsatisfied at the end
must have lost every available symbol it missed to its unique
outneighbor. This accounts for at most $a$ losses, a contradiction.

In particular at the threshold, for **each** $d\ge1$, the short
intersections of the $(rd)$-fold colorings of $H$ on $3td$ symbols
are exactly all the $(td)$-fold colorings of $G$ on those very
symbols. Thus an $s$-fold coloring at three can be lifted on
$z$ copies of its alphabet if and only if $t\mid zs$. The least
positive replication is $t/\gcd(t,s)$.
