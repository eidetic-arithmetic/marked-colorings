# Two complementary pairs on the same tree

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use [active traces on five marked points](five-blocks.md#theorem)
with weights $w_i$ totaling $W$ and $W+3$ available names.
No three disjoint triples are assumed.

**If at most one weight is positive, two disjoint active triples
cannot reach their reversal** by moving one triple through an
active four-set avoiding the other. More generally choose any
four of the marks, forming a set $S$. The same impossibility
holds if, for each $i\in S$, at least $w_i$ names occur in
every entry
$$
                   M_{ij}(D),\qquad j\in S-i ,
$$
over the triples $D$ in the two positions along the path.
It suffices to take the intersection just at the turns defined
below. The weight of the fifth point $h$ is arbitrary and no
persistence is required in its columns.

This extends the [three-name argument](triple-winding.md#theorem).
A single column travels on a tree. Here we place two columns on
the **same** tree and use their distances both within and across
the two triples.

## A fact about moving two ordered pairs

In a tree place two ordered pairs $(a,b),(c,d)$, each of equal
or adjacent vertices. Always require
$$
                            a\ne d,\qquad b\ne c.
$$
A move changes just one ordered pair, with each entry moving
by at most one edge. Suppose the positions reach their reversal.
Follow the first entries $a,c$ along the path and let $T_1$ be
the subtree they traverse together. Define $T_2$ similarly for
$b,d$. These are connected by the exchange of positions.

If $T_1\cap T_2$ has no vertex of degree at least three **in
the intersection**, both ordered pairs are constant through
the path.

If the subtrees are disjoint, the only possible ordered pair
is the unique shortest connection between them. Otherwise
their intersection is a path $R$, possibly one vertex. Project
each entry to its nearest point on $R$. In each ordered pair,
at least one entry is on $R$: a path from $T_1$ to $T_2$
passes through $R$, and the two entries are at distance at
most one. Record the midpoint on $R$ of the projected entries.

If the midpoints ever coincide then the pair values are frozen.

* At an edge midpoint both pairs use its two endpoints in the
  same order by the cross inequalities. With one pair fixed,
  the other can neither switch endpoints nor move out along
  either side while keeping its entries within one edge.
* At a vertex $v$ each pair actually contains $v$ and the
  other entry is at $v$ or outside $R$. The inequalities
  force both to use $v$ in the same entry only, say the first.
  With one pair fixed, the other second entry cannot reach $v$.
  It must stay in its component off $R$, which misses $T_1$.
  Since the two entries stay within one edge, the first stays
  at $v$ and the second at its original neighbor.

Otherwise the midpoints cannot pass one another. Their changes
are at most one, in units of an edge. A strict passage must
jump by one over a stationary midpoint halfway between the
two values. A move between consecutive vertices of $R$ requires
both entries to move from the first vertex to the second:
an off-path entry cannot reach the other vertex or an off-path
neighbor of it in one step. The stationary pair at the intervening
edge midpoint forbids this. A move between the midpoints of
two consecutive edges uses their common vertex in one entry
before the move and the other entry afterwards, since no entry
can move two edges. Now the stationary pair with that vertex
as midpoint must actually contain it, also impossible.
The preserved order excludes reversal, proving the fact.

## Turns and the four remaining marks

Suppose there is a reversal. Repeat the path with positions
exchanged, and continue periodically. A turn is a configuration
where the moving position changes, so each triple there is
stationary on one of the adjoining runs. Take a full exchange
from one turn to the corresponding turn with positions exchanged.
This convention includes the junctions of the original paths.

For each $i\in S$ keep $w_i$ of the common names as $R_i$.
These sets are disjoint. Compare entries at a turn with the two
disjoint marked pairs $ik,jl$ to separate $R_i,R_j$. Each entry
$M_{ij}(D)$ at a turn avoids $R_k$ for $k\in S\setminus\{i,j\}$
by using the complementary pair on the opposite triple.
After removing $R_i,R_j$ the entry therefore has a single name
$f_{ij}(D)$ from the remaining $w_h+3$ names.

Here are the constraints on these six values.

1. On each triple at a turn they use at most two names.
   Indeed if $B$ stands still for a move through $X$, the
   palette $V_h(X)$ at $X+h$ avoids all six entries at $B$,
   including all four groups, and uses $w_h+1$ names.
2. In the run with $B$ fixed, for each $i\in S$ there is a
   two-name list $E_i(B)$ for the three values $f_{jk}$ on
   pairs avoiding $i$, at **both ends** of the moving position.
   Take the complement of $M_{ih}(B)$ and delete the three
   groups indexed by $S-i$. The complement contains these
   groups by comparison with the opposite turn triple.
   This gives exactly two names, possibly including a name
   from $R_i$.
3. The two positions give different values on complementary
   pairs of $S$.
4. For any one column $ij$, the distinct changes between
   successive turns use edges forming a star on the remaining
   names, allowing a single edge or no change. If at least
   three edges are used, on **every** change the stationary
   triple in this column has the center name.

For the last claim use the [tree of lists](triple-lifts.md#theorem)
on the full entries of this column. Each change between turns,
say $r$ to $s$, uses a varying step with list
$R_i\cup R_j\cup\{r,s\}$, since every pair of the stationary
triple bounds the whole run by one such list. The common
$d$-subset for $d=w_i+w_j+1$ gives a common endpoint if there
are two or more change edges. By
[intersection with all the other lists](triple-lifts.md#intersections-of-lists),
the stationary value for a change lies on every other change
edge. This proves claim 4.

## Lifting two columns together

Fix complementary pairs $I,J$ of $S$. Choose a third pair $G$
sharing a point with each. Use the star of changes in column
$G$ as a tree with the names as vertex labels. If there is
no change, use a single vertex, since reversal gives the
same value to both positions. All values of column $G$ at
turns are in this tree by following one position and then
the other. At each vertex add one leaf of each label different
from its own and missing from its neighbors. Only do this for
the original vertices. Each original vertex now has a unique
neighbor of every other label, and at every vertex distinct
neighbors have distinct labels.

For a triple at a turn, start at its original vertex for $f_G$.
Place $f_I,f_J$ at that vertex or the corresponding neighbors.
The two placements agree or are adjacent by claim 1. They are
unchanged when the triple stays fixed. Across a run each
placement moves by at most one edge: indeed $I,G$ together
miss one point $i$ and claim 2 confines both columns at both
ends to $E_i(B)$. If $f_G$ changes, these two labels are exactly
the ends of the edge traversed by $f_G$. If it stays fixed,
a change of $f_I$ can only be between that fixed vertex and
one neighbor. The argument for $J$ is identical.

This realizes the two ordered pairs of the tree fact, with
the cross inequalities from claim 3. A branch in the intersection
of their two traversed subtrees would give three changes with
different edges incident to the same vertex in **each** column
$I,J$. These project to three distinct edges with center the
vertex label $r$. By claim 4 a change along one of those edges
in column $I$ gives a turn with both $I$ values equal to $r$.
Neither $J$ value can then be $r$. There can be no subsequent
change in $J$ since the first such change would require a
stationary $J$ value of $r$. This contradicts periodicity.
Thus there is no such branch, and the tree fact forces constancy
of both columns through the turns.

## Constant columns are impossible

By reversal, at all turns the two triples now have the **same**
six values. Complementary pairs differ. Exactly two names occur,
each on three edges of $S$. At least three triangles of $S$
use both: two monochromatic triangles would have a common edge
and use one name on five edges.

Choose $i\ne j$ so the triangles avoiding them both use the
two names. At a turn with $B$ stationary on a run through $X$,
the list $E_i(B)$ consists of those two names. But the palette
$V_j(X)$ at $X+j$ avoids both by comparison with the entries
at $B$ on the triangle avoiding $j$. It also avoids every
$R_k$ for $k\in S-j$ by the same comparison. So it uses some
name outside all four groups, since it has size $w_j+1$.
That name belongs to $E_i(B)$ by comparison with $M_{ih}(B)$,
a contradiction.
