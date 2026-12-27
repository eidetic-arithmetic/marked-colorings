# Separating the fourth color

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The test

In a partial proper three-coloring of the five-sets of twelve
points, suppose the misses are pairwise intersecting. Give them
color 4. A four-set $A$ is rainbow if its extensions see all
four colors. Write $P_i(A)$ for the points extending it in
color $i$. Each transversal $T$ of these four parts gives a
transition to the complementary four-set
$B=U\setminus(A\cup T)$. Each $t\in T$ keeps its color at $B$,
by disjointness from the other three witnesses at $A$.
These are exactly the [rainbow pairs](rainbow-pairs.md#theorem).

In a connected component of the transitions let
$H_i=\bigcup_A P_i(A)$. Use any component with an odd number
of interlacing transitions in one order. Such a component exists
by the linked theorem.

**If $|H_4\cap(H_1\cup H_2\cup H_3)|\le 1$ in this component,
there are at least 90 misses.** This test requires no restrictions
on blank six-sets or the mixing of the three ordinary colors.
An equivalent hypothesis is that for each $A$ and each $x\in A$,
the sites $B+x$ over all neighbors $B$ are either all missed
or all colored. In particular the conclusion holds if each
rainbow four-set of this component has exactly one missed
extension.

The case of a three-point block for color 4 needs particular
care. There can be only 81 misses directly visible as extensions
of the component. We find the nine further misses by comparing
sites with zero and three points in the block.

## Projecting the component

Interlacing parity in any one component is independent of order
and sign switches by [the word argument](Private-Interlacing.md#parity-within-one-component).
Indeed each possible signed face with one entry deleted has
zero or two completions, according as the five remaining points
fail or succeed in exhibiting all four colors at the complete
side. Odd parity also implies a nonbipartite component. Otherwise
orient every edge from one class to the other, giving a signed
cycle by the same completion rule. The sum of the two alternating
indicators would vanish on this cycle by the
[word identity](rainbow-pairs.md#signed-faces-and-alternating-words).

As in [the three-color argument](Exchange-Blocks.md#a-point-cannot-separate-the-colors),
a single common point is impossible. Here are details. Fix $x\in A$.
If a transversal producing $B$ gives $B+x$ color $i$, return from
$B$ using $x$ in place of $t_i$, giving $A'=A-x+t_i$. At $A'$
every point $q$ of color $j\ne i$ at $A$ has color $i$ or $j$.
Use a transition from $A$ with $t_i,q$ and witnesses of the other
two colors. Both of those latter witnesses on the opposite side
are disjoint from $A'+q$. If $x$ is the only possible shared
point between the two groups of colors, a change of group at $q$
is impossible. Thus the value $i$ persists under all changes
to representatives of the other group, by returning from $A'$
using $x$ and those new choices. Values in opposite groups
therefore cannot both occur, as their sets of choices would
intersect.

This proves the stated test on $B+x$, which is automatic for
unshared $x$ as well. Assign to an interior point at each vertex
the resulting group at its neighbors. These group assignments
extend the exterior assignments consistently across every
transition. Thus there are fixed disjoint blocks $S,W$ for
color 4 and the ordinary colors. This also proves the converse.
If the fourth part has size one throughout, it must be the
same singleton across every transition.

On each edge $|A\cap S|+|B\cap S|=|S|-1$. By connectedness
and the odd cycle, $|S|=2p+1$ and $|A\cap S|=p$ throughout.
By a transition and return one can exchange any point of $A\cap S$
with any point of $S\setminus A$. The three ordinary choices
were arbitrary and keep their colors. Consequently the component
is the product of the $p$-layer on $S$ and a reversible
three-color system $\mathcal Y$ of $r=4-p$ sets on the $2r+3$
points of $W$. Its labels define a partial proper coloring of
all extensions $Y+t$ of its members. Lift each such site by
an arbitrary $p$-set of $S$ to see consistency, using two
disjoint lifts to check properness.

For $r>0$, the projected system still has odd interlacing
parity. Place $S$ first in the order. Over each unordered
interlacing pair downstairs there are exactly $2p+1$
interlacing lifts. Once the omitted point of $S$ is chosen,
the alternating memberships on that block are forced by
the first point of the pair in $W$. Other pairs give none.

All sites
$$
                   F\cup Y,\qquad F\in\binom S{p+1},
                          \quad Y\in\mathcal Y                 \tag{1}
$$
are missed. For $p=0$ the [eleven-point bound](Signed-Pairs.md#the-result)
gives 90 directly. For $p=4$ we already have 126. For $p=3$
the odd cycle on the projected singletons gives at least three
members, hence 105 misses.

When $p=2$ the graph on $W$ with edge family $\mathcal Y$
is nonplanar. Indeed in a convex drawing an odd number of
transition pairs cross. The parity of these crossings cannot
change upon moving an edge, since the transition partners of
that edge have even degree everywhere by the completion rule.
More explicitly, the old and new arcs together form a closed
walk modulo two and meet this even graph an even number of
times, with crossings counted in general position. A planar
drawing can use the same vertex locations by a homeomorphism
of the plane. This contradicts odd parity. At least nine edges
are required by Kuratowski's theorem, giving at least 90
misses in (1).

## A gap on nine points

For $p=1$ we use the following statement independently of the
four-color setting.

**Take a connected reversible three-color system of triples
on nine points, with odd interlacing parity and a consistent
partial proper coloring of their four-set extensions. If it
has at most 29 triples it is the 27 transversals of three
disjoint triples, with the exterior colors given by those
blocks.**

First all profiles are $(2,2,2)$. We give the short finite
certificate for this step. Use the
[ordered matrices](Signed-Pairs.md#ordered-pairs-of-vertices)
and [charges](Signed-Pairs.md#the-charges) there for ordered
pairs $A,X$ of members. Here $A,X$ have size three, so the
row sizes are $(3,s_1,s_2,s_3)$ for the sorted profile $s$
at $A$. Use the same necessary restrictions on identical,
disjoint, one-exchange and two-exchange pairs. The arguments
there depend only on the size of the differences and the
three available colors. Use the **T**, **H**, **I**, **C**
charges, with these specifications.

* For **H**, changing all three representatives on return
  now gives a disjoint pair. Both counts in **H** may contribute
  to a single matrix.
* For **I**, use just signed order tests on nine points with
  no toggles. Sign masks count positions starting with the
  low bit. Odd parity of every test follows by the same
  completion and word argument.
* For **C**, use $29[A=X]-1$. The coefficients in
  [the table](separated_four.txt) have denominator $10^9$.
  No **R** charge is needed.

Add $[A=X][s\ne(2,2,2)]$. Average over all ways of sorting
colors at the first member, and then over both orientations
of each pair. Run
`python3 -B separated_four.py` with assertions enabled.
The [checker](separated_four.py) verifies in integer arithmetic
that this average is at most $10^{-6}$ on all 1,734 matrices.
As before, **T** and **H** sum to zero, while **I** and **C**
have nonnegative coefficients and nonnegative sums. Thus there
are at most $29^2/10^6<1$ exceptional profiles.

Fix any $A$ now. Its eight choices $T$ form a cube. At the
corresponding neighbor $B$ the points of $A$ receive the
three colors in some permutation, since $T$ already takes
one point of each color. Return from $B$, changing representatives
for a subset $I$ of the colors. For any specified $I$ and any
choices of $t_i$ for $i\in I$, this gives at least one member
whose difference from $A$ on the new side is exactly these
$t_i$. Thus there are at least $3^3=27$ members.

If the permutation changes across a cube edge in direction $i$,
the interior point of color $i$ changes. Indeed the two neighbors
differ by exchanging two points of color $i$, so at each
remaining point a change of label must involve $i$ by the
one-exchange restriction. Return changing the two colors
**other than** $i$. The added points at $A$ are the same
in these two returns but the retained point is different.
Thus this cube edge gives an extra member over the 27.
Different edges have different added pairs. Any nonconstant
permutation function changes along at least three edges,
since the cube is three-edge-connected. For example for a
nontrivial cut from one value, the smaller side has size
$1,2,3$ or $4$ and spans at most $0,1,2$ or $4$ edges,
respectively. This would give 30 members.

Consequently every point of $A$ has a fixed color at all
neighbors. As this holds at every member, extending the colors
to interior points gives one global partition by connectedness.
Each block has size three by comparing its two exterior parts
on a transition. All 27 transversals occur, proving the gap.

## Nine further misses

Suppose $p=1$ and (1) gives fewer than 90. By the gap,
$S$ and the three ordinary blocks $W_i$ all have size three.
We have the 81 misses (1) and every
$\{f\}\cup Y+t_i$, $f\in S$, $t_i\in W_i\setminus Y$,
has color $i$.

Fix $Y=\{y_1,y_2,y_3\}$, writing $y_i\in W_i$.
The three sites $S\cup(Y-y_i)$, when colored, have one common
ordinary color. The six sites obtained by deleting one point from
$W\setminus Y$ must be colored, being disjoint from (1).
For every $i$, the remaining five points after deleting
$t_i\in W_i\setminus Y$ cannot have color $i$, by the witness
$\{f\}\cup Y+t_i$. Thus these six sites use at least two colors,
and all avoid $S\cup Y$.

Let $i$ be the common ordinary color, arbitrary if none occurs.
If $S\cup(Y-y_i)$ is missed, charge one to it. Otherwise it
has color $i$. Choose $t_j,t_k$ from the two other exterior
parts, and put
$$
                         B=W\setminus(Y+t_j+t_k).
$$
The site $B+y_i$ cannot have color $i$, since it avoids
$S\cup(Y-y_i)$. Nor can it have color 4, since it avoids
$F\cup(Y-y_i+t_i)$ for any pair $F\subset S$ and any
$t_i\in W_i\setminus Y$. Relabel $j,k$ if necessary so that
$B+y_i$ has color $j$. Then $B+t_k$ has color $k$, as it
avoids $S\cup(Y-y_i)$, $F\cup Y$ and $\{f\}\cup Y+t_j$.

For each pair $F\subset S$ the site
$$
                           F\cup(Y-y_i+t_j)                    \tag{2}
$$
is therefore missed. It avoids $B+y_i$, $B+t_k$ and $B+z$,
where $z$ is the point of $S\setminus F$ and $B+z$ has
color $i$ by the block witnesses. Charge $1/3$ to each of
these three misses.

A miss using all of $S$ takes at most three units, since its
other two points determine two coordinates of $Y$. A miss
of type (2) takes at most two units, since either of its
two points in $W_j$ can be the added point and the missing
coordinate in $W_i$ has three choices. These misses are all
outside (1). The 27 units force at least nine additional
misses, as required.

At equality in this last case every charge must be to a
site containing all of $S$. Every $Y$ has exactly one such
miss among the three deletions since each charged site must
receive all three units. The deleted index $i$ is constant
along each coordinate line. In direction $i$ the same site
is missed, and in either other direction the shared deletion
is colored $i$. Thus $i$ is constant globally. The nine
additional misses use all of $S$ and one point from each
ordinary block other than $W_i$.
