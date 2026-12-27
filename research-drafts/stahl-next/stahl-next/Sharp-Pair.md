# The sharp bound when one direction is a single flag

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Suppose a direction of the six-cube has just two marks, opposite
and flagged. Then **there are at least 32 marks** under the
[matching cube tests](Matching-Squares.md#an-exact-projection).
This improves [the bound of 31](Paired-Slabs.md#applying-both-stability-bounds).
In particular, to get below 32 using a two-mark direction, its
pair bits must vanish everywhere.

The proof uses a distinction between adjacencies of parallel marks.
The square witnessing an adjacency might require no mark at all.
The obstruction to assigning the same marks to two projected cubes
can force an adjacency on a square with nonzero curl, or a choice
of two transverse directions witnessing adjacencies at one edge.

## Adjacencies in a projected cube

Call an axis live if it has a mark. As in [the first stability
bounds](Paired-Slabs.md#stability-in-dimension-five), an adjacency
in direction $j$ consists of two unflagged marked $j$-edges on a
square with a live transverse direction. Call a direction strong
in a particular projection if

1. it has an adjacency on a square with nonzero curl, or
2. one of its edges participates in adjacencies with two different
   live transverse directions.

Here are the new five-dimensional bounds.

* At 17 marks at most three directions are strong.
* At 18 marks with at most two flagged pairs in total and at least
  two unflagged marks in each direction, at most four directions
  are strong.

The [finite proof](#replay) is given below. We also need two
consequences for projections with an absent axis.

**At 16 marks, if three directions have unflagged marks, at least
four directions are live. At 17 marks, if exactly four are live
and each has at least two unflagged marks, at most one direction
has an adjacency.**

Indeed, in any absent direction move the constant to another
direction and set the edge bits to zero by the [usual gradient
change](Curl-Projection.md#the-repair-table-in-every-dimension).
The vertical squares require zero curl, so the remaining bits
are the same on both halves. All remaining pair and square
requirements are identical in the two halves. Repeat for all
absent axes. For fixed remaining bits the mark requirements are
independent in the different directions, since a nonzero curl
requires a mark in **each** of the two directions. Thus we have
identical copies of the same minimization problem in each
direction.

At 16 marks with exactly three live directions, the four copies
all have exactly four marks by [sharpness through dimension
five](Matching-Squares.md#sharp-through-dimension-five). Each
direction in every copy uses its minimum, hence also the same
number of unflagged marks. With an unflagged mark in all three
directions no flag can fit. But with zero pair bits the curls
are invariant under opposition, since
$c_{ij}+Bc_{ij}=D_jr_i+D_ir_j$. Each live direction must
participate in a nonzero curl by minimality, so needs marks on
two opposite squares. Six marks cannot fit.

At 17 marks with four live directions the two copies have sizes
eight and nine. In the second, at most one direction uses more
than its own minimum. Each live direction is present in the
smaller copy since otherwise its only possible mark would be
the sole extra mark. Any minimum direction exhibiting an
adjacency in either copy could be used with minimum choices
in the other directions and this eight-mark solution repeated
twice. That would give a 16-mark five-cube with an adjacency,
[already excluded](Paired-Slabs.md#stability-in-dimension-five).
This proves both observations.

## Positioning one duplicate

Use [the two projections with the assignments exchanged at
the opposite center](Paired-Slabs.md#localizing-the-cost-of-a-conflicting-assignment).
Write $t$ for the number of conflicting directions, those
in which assigning the marks without duplication is impossible.
Each allows one duplicate. We recall the precise choice to see
what kind of adjacency it supplies.

In a conflicting direction $j$ both pair bits through the
centers vanish. Use $p$ for the center with the required
vertical curl in direction $j$ and $e$ for its reduced $j$-edge.
The original mark on $e$ is single, in physical slab $s$.
Here we name the projections so that the assignments at $p$
are kept and those at the other center $p'$ exchanged.
Consider the [graph on single edges and its pins](Paired-Slabs.md#what-a-necessary-duplication-entails).
A path joins pins of opposite kinds. Every step of it requires
a square in both projections. In particular it has at least
three vertices, and the direction $j$ must be live in both
projections. The choices below give **at least two unflagged
marks** there in each, by the alternating path argument in
[the adjacent pair construction](Paired-Slabs.md#producing-an-adjacent-pair-in-dimension-six).

* If $e$ has a neighbor in the graph, exchange all the assignments
  of this direction and duplicate $e$. This gives an adjacency
  with nonzero curl in projection $s$.
* Otherwise let $H$ consist of the neighbors of $e$ in the reduced
  cube pinned at $p$ whose components also have pins at $p'$.
  This set is nonempty. If it has just one member, exchange
  that component and duplicate the member as in the same
  construction. Other components have at most one kind of pin.
  The first edge on a path from the duplicate to an opposite
  pin gives an adjacency with nonzero curl.
* If $|H|\ge2$, exchange the assignments of this direction and
  duplicate $e$. Every member of $H$ was marked in the other
  physical slab, so is now together with $e$ in projection $s$.
  If at most one transverse direction is absent there, this gives
  an adjacency. If none is absent, it gives the second condition
  for a strong direction.

The last choice does not require any components of $H$ to agree.
The duplicate at $e$ covers every pin at $p$ in those components.
Both the existence of the paths and the asserted counts of
unflagged marks are independent of liveness. We can therefore
make all choices first and read off liveness afterwards.

## Reaching thirty-two

Suppose there are 31 marks, using [the earlier bound](Paired-Slabs.md#applying-both-stability-bounds).
The two projected cubes have at most $29+t$ marks between them.
Each needs at least 16, so $t\ge3$.

* If $t=3$, both have 16 marks. Both have at least four live
  directions by the three unflagged directions above. Every
  conflict therefore gives an adjacency, impossible at 16.
* If $t=4$, each projection has all four conflicting directions
  live. An adjacency for every conflict must be in a 17-mark
  projection, since 16 allows none. If this projection has only
  four live directions, it allows just one direction with an
  adjacency by the second observation. If all five are live,
  all four conflicts give strong directions there, again
  impossible.
* If $t=5$, each of the five directions is strong in at least
  one projection. The five paths require at least twenty
  original single marks including the required center marks.
  Off the centers each flag requires two double marks, and
  there are no flags through the centers. Thus each projection
  has at most $\lfloor(29-20)/4\rfloor=2$ flagged pairs. If both
  have at most 17 marks, the
  [earlier stability bound](Paired-Slabs.md#stability-in-dimension-five)
  allows adjacencies in at most two directions per projection.
  Otherwise we have sizes 16 and 18 and all five directions
  must be strong in the latter, contrary to the second new bound.

This excludes every case.

## Replay

Use [the same reduction](Matching-Squares.md#finite-reduction)
and [the extra clauses](slab_stability.py). For each direction
designate possible adjacencies by requiring both marks, both
pair flags zero and liveness of the transverse direction.
On such an adjacency the ordered square bit $a_{ij}$ equals
$c_{ij}$ since $D_jr_i=0$. Require this bit for the first kind
of witness or require two adjacent pairs at a common edge on
different transverse axes for the second. Demand at least four
strong directions at 17 marks and all five at 18. In the second
case bound the sum of flags by two and require at least one
unflagged mark on each axis after any single omission on it.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B slab_stability.py --checker /tmp/square_rup
~~~

The [checker](square_rup.cpp) derived the empty clause in all
24 cases at 17 marks and all 20 at 18, with respectively
1,140,259 and 765,435 checked RUP inferences using CaDiCaL 2.1.2.
