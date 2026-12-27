# A single flag in its direction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Localizing the cost of a conflicting assignment

Use the [ordinary curl tests](Matching-Squares.md#curl-and-removing-a-flag)
with $n\ge6$ even. Suppose the marks in some direction $v$ consist
of just one pair of opposite edges, and $r_v=1$ there. Write $p,p'$
for the corresponding antipodes in the reduced cube of dimension
$n-1$. Then
$$
                  m\ge 2b_{n-1}+2-(n-1).
$$
The [stability argument](#applying-both-stability-bounds) below
strengthens this to **$m\ge31$ in dimension six**.

Rebase as in the [projection](Curl-Projection.md#the-repair-table-in-every-dimension)
with $\delta_v=0$ and $g_v$ supported at $p$. The horizontal edge
lists $g^0,g^1$ coincide except possibly at edges meeting $p,p'$.
For the two projections take the original lists on the star of $p$
and exchange the lists on the star of $p'$. On every other edge use
the common bit. The square sums at $p$ retain their order, those
at $p'$ exchange it, and all other square sums coincide across the
two copies. The pair tests through $p,p'$ are precisely the original
ones, meaning the same slab at $p$ and its opposite at $p'$. Off
these stars they are unchanged in both slabs, so a nonzero one
already requires both lifts of the respective edges.

In direction $j\ne v$ let $e,e'$ be the reduced edges through $p,p'$.
Let $x,y$ be the original $r_j$ values of the lifts at $e$.
Then
$$
           x+y=1+c_{vj}(e)+c_{vj}(e').
$$
Here $c_{vj}$ is the original vertical square sum.
We can always assign the original horizontal marks to the projections
with **at most one duplication in direction $j$**.

* If $x\ne y$, both $e,e'$ have marks, and if both are single then
  their original slabs differ. Keep the assignment at $e$ and
  exchange it at $e'$. The [checkerboard rule](Checkerboard-Slabs.md#assigning-the-singleton-copies)
  exchanges the entire component of a single $e'$ among single
  edges adjacent with opposite original assignments. It cannot
  affect a single $e$, by the even distance $n-2$. At $p$ or $p'$
  every required square contains the corresponding marked edge,
  so its two parallel assignments work by the same argument as in
  that rule. Away from these stars both square sums agree, and
  coverage is preserved.
* If $x=y=1$ both edges have double marks. Keep every assignment,
  since all changed squares requiring $j$-marks contain one of
  these edges.
* If $x=y=0$, exactly one of $c_{vj}(e),c_{vj}(e')$ is one.
  Thus at least one of $e,e'$ has a mark, say $e$, after exchanging
  the centers and the names of the projections if needed. Exchange
  the two original assignments everywhere in direction $j$, then
  make $e$ double if necessary. This covers both centers, all
  other squares, and the pair tests.

Thus the total projected cost is at most $m-2+(n-1)$ as asserted.

## What a necessary duplication entails

In the last case, consider single edges as vertices of the
$(n-2)$-cube obtained by omitting $v,j$. Join two single edges
when their square needs $j$-marks in **both** slabs. They are
then in opposite original slabs and this assignment remains valid
if exchanged on a whole component.

On squares requiring just one $j$-mark across the two copies,
pin the original assignment of each participating single edge
at $p$, the exchanged assignment at $p'$. Here we mean only
the edges whose marks actually supply the required slab, and
no pin is needed when there is a double edge. These squares all
meet one of the two centers. Unless a component receives pins
of both kinds, the assignment can be made without any duplication.

Suppose in fact **no assignment without duplication** works,
even allowing unused original marks. As above $x=y=0$ and $e$ is
single. Call this a conflicting direction.

A component connecting pins of both kinds supplies a path of
single edges from distance at most one of $e$ to distance at
most one of $e'$. Its length is at least $n-4$. If it does
not start at $e$, the edge $e$ is still present outside the
interior of a shortest such path, or the path itself contains
$e$ and has length at least $n-3$. Thus at least $n-2$
single edges in direction $j$ are necessary. None can be part
of a projected flag, since the only positions where a flag
could require just one original lift are $e,e'$, and $x=y=0$.
The path uses at least $n-4$ distinct transverse directions
and has a square required in both projections for every step.

## Producing an adjacent pair in dimension six

Call a transverse direction live in a projection if it has at
least one mark there. Suppose at least four directions conflict.
For each conflicting direction $j$ we can place the one duplication
so that

1. both projections have at least two unflagged marked $j$-edges,
2. one projection has two parallel unflagged marked $j$-edges in
   a square with a live transverse direction.

Here an unflagged edge is one with pair bit zero.
All conflicting directions are live in both projections from the
path of required squares. Thus at most one of the five directions
can be absent in either projection.

Use the graph of single edges just described, with $e$ single
at the center $p$. Let $s$ be its physical slab. First suppose
$e$ has an incident graph edge. Exchange assignments throughout
direction $j$ and duplicate $e$ as in the original construction.
The other vertex of that graph edge was in slab $1-s$, so is now
together with $e$ in projection $s$. The square is required in
both projections and hence its transverse direction is live.

Otherwise consider the neighbors of $e$ receiving pins at $p$
and in components also pinned at $p'$. At least one exists by
conflict, since $e$ itself is isolated. Each such neighbor is
in original slab $1-s$ since the corresponding square through
$p$ needs a mark there and $e$ does not provide it. With at least
two such neighbors the same duplication at $e$ gives an adjacent
pair in projection $s$ along a live direction, since at most
one transverse direction is absent.

If there is just one such neighbor $f$, exchange its component
and duplicate $f$ instead. Keep $e$ fixed. No square requiring
both slabs is lost. All pins from $p'$ are respected in the
component, and its only pin from $p$ at $f$ is covered by the
duplication. On other components follow their sole type of pin
or choose freely. A graph edge from $f$ along the path to a
pin from $p'$ now supplies the adjacent pair across a live axis.

In the first two constructions the path connecting pins has
at least three vertices alternating between the slabs, with
$e$ at an end or separate if the path has just three vertices.
More precisely, if it contains $e$ it has at least four vertices,
two in each slab. Otherwise it contributes at least one in each
slab besides the duplicated $e$. In the last construction use
the path from $f$, with at least two further vertices in
alternating slabs. All these single edges have pair bit zero,
giving both assertions.

## Stability in dimension five

For a direction $i$ of a five-cube call an adjacency a pair
of unflagged marked $i$-edges on a square whose other axis is
live. Then

* at 16 marks **no direction** has an adjacency,
* at 17 marks, if every direction has at least two unflagged
  marks and at most two flagged pairs, **at most two directions**
  have an adjacency.

We use the [finite reduction](Matching-Squares.md#finite-reduction)
and its independent RUP checker. The [generator](checkerboard_tight.py)
takes all reduced cases at limit 16, and at limit 17 skips those
whose largest flag set has more than two elements.
For 17 marks, designate at least two unflagged marks on each axis
by requiring one after each possible single omission.
For each limit, designate one or three directions respectively,
each with an adjacency. Each chosen adjacency requires the
two marks, zero pair bits and a mark somewhere along the transverse
direction. The additional conditions are symmetric in the axes and
under translations, so the same reductions apply.

With CaDiCaL 2.1.2 the 24 cases at limit 16 gave 789,655
checked inferences and the 20 at limit 17 gave 761,868.
For replay use

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B checkerboard_tight.py --checker /tmp/square_rup
~~~

## Applying both stability bounds

Suppose $m\le30$ in dimension six. If $t$ directions conflict,
the two projections have at most $28+t$ marks in all. Each needs
at least 16. Thus $t\ge4$ and we may use the adjacent pair
construction in each conflicting direction.

For $t=4$ both projections have exactly 16 marks, contrary to
an adjacency. For $t=5$ each projected direction has at least
two unflagged marks. The five paths require at least $5\cdot4=20$
original single edges in all, leaving at most eight original
horizontal marks on double edges. Every projected flag now needs
two double edges, four original marks, since $x=y=0$ in all
directions. Hence each projection has at most two flagged pairs
in total. The projections together have at most 33 marks, so
one has 16 and the other at most 17. They can exhibit adjacencies
in at most two directions altogether, contradicting all five.
This proves the 31-mark bound.
