# A path criterion for the full marked formula

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A question on the Boolean lattice

Let $n>2k$. Color all sets of size at most $k$ low and
all sets of size at least $n-k$ high. On the intermediate
levels choose either color, subject to opposite colors on
complementary sets.

**Question.** Is there a $k$-set $S$ and a path from $S$
to its complement, toggling each point once, such that
every deletion goes from high to low?

Equivalently, one may insert points at will, but can drop
a point only across the specified cut, in the indicated
direction. A successful path makes $k$ such drops, all of
points originally in $S$. It stays in levels $k$ through
$n-k$ since a deletion cannot start at level $k$ or end
at level $n-k$, and the final level is $n-k$.

An affirmative answer at $(n,k)$ proves **every fold with
arbitrary point weights** at that order and rank. For example,
the path exists if the cut is determined by size, even allowing
several reversals. Choose consecutive levels $t,t+1$ colored
low, high in that order. Insert $t-k$ points, alternate one
insertion and one deletion $k$ times, and insert the rest.
This includes the case $n=2k+1$.

## An integer inequality on every path

Take positive integer weights $u_i$ with sum $U$, and
$0\le r<k$. Suppose there is a coloring at demand
$u(S)-r$ on each $k$-set with
$$
                       N=U-2r-1
$$
names, padding with unused names if necessary. Here $u(S)$
is the sum of the weights in $S$. This formulation includes
$kq-r+e(S)$ by taking $u_i=q+e_i$.

Extend each color to a maximal intersecting family of
nonempty subsets of $[n]$. It is upward closed, and
contains exactly one of any set and its complement. Indeed
if a nonempty set is absent then some member is disjoint
from it, forcing its complement in by upward closure. The
whole ground is present. Thus the set $P(A)$ of extended
names at $A$ increases under inclusion and is complemented
under complementation.

Define
$$
           F(A)=u(A)-|P(A)|,\qquad F(A)+F(A^c)=2r+1.
$$
For every path $S\to S^c$ toggling each point once, even
with arbitrary starting size, one has
$$
      \sum_{\text{deletions }A\to A-i}
                  \big(F(A)-F(A-i)\big)\ \le\ F(S).             \tag{1}
$$
Indeed the total weight removed is $u(S)$. Each of the
$|P(S)|$ original names must disappear at least once since
none is present at the end. Disappearance occurs only on
a deletion. Subtract the total number of disappearances
from $u(S)$. The slack in (1) counts disappearances beyond
the required first ones, including all disappearances of
names absent at the start.

Color the intermediate levels low for $F\le r$ and high
for $F\ge r+1$. On the two boundary levels $k,n-k$ the
same rules give the required colors by the demands and
complementation. Set the colors outside the band as in the
question, irrespective of $F$ there.

On a successful path each summand of (1) is at least one
by integrality. Thus $k\le F(S)\le r$, impossible.
The upper bound $U-2r$ uses one star per unit of $u_i-1$
and the ordinary $k-r$ construction. At $n=2k$ equality
already follows from a complementary pair.

The numerical test is more flexible. It suffices to find
a single path starting at a $k$-set with total decrease on
deletions at least $r+1$, even allowing some negative terms.
In particular one can afford $k-r-1$ deletions with zero
decrease if all others give at least one. This is why a
failure of the binary question alone would leave the coloring
problem open. Also, for every pair of disjoint sets $A,B$,
$$
                       F(A\cup B)\le F(A)+F(B),
$$
since $P(A)$ and $P(B)$ are disjoint subsets of $P(A\cup B)$.

## Relation to instability in consensus

Fernandes and Stein, [*Geodesic stability for memoryless
binary long-lived consensus*](https://arxiv.org/abs/1102.4100),
Conjecture 1.2, ask whether every binary coloring with the
two prescribed radius-$k$ balls in the $n$-cube has a
geodesic with at least $2k+1$ changes. This is the problem
of Dolev and Rajsbaum. The conjecture allows arbitrary
intermediate colors without antipodality. In our question
each of the $k$ deletions requires a preceding change from
low to high, and a final such change is needed too. The
specific starting level and direction of the deletions
matter for (1).

For **$n=2k+2$** put $m=k+1$. On the antipodal colorings
in the question the following conditions are equivalent.

1. A successful path exists.
2. There is a cube geodesic with at least $2m-1$ changes.
3. In the Johnson graph of $m$-sets on $2m$ points, there
   is a monochromatic geodesic of length $m-1$.
4. In that graph there is a geodesic of length $m$ to a
   complement with only one change.

Here a Johnson step exchanges one point for another. Along
a geodesic each point participates at most once.

The implication from 1 to 2 was just proved. For 2 to 3
extend to a full cube geodesic. Its ends have opposite
colors, so exactly one step preserves color. Move that step
to the end by rotating the path, appending the removed
prefix with all sets complemented. The first $2m-1$ edges
now change color. All lie between the middle layer and one
of its two neighbors. The $m$ visits to the middle layer
have the same parity of time, so have one color. Each pair
of successive visits exchanges distinct points, giving 3.

For 3 to 1 complement if needed to take a high path on
the middle level. Its first and last sets share just one
point, and one point occurs in neither. Start by inserting
the shared point into the other $m-1$ points of the first
set. Execute each exchange by deleting first, then inserting.
These are the $k$ required deletions from high to low.
Finish by inserting the unused point. For 3 to 4 make
the unused exchange last. Conversely rotate 4 to put the
unique change last.

In fact a monochromatic Johnson geodesic of length $m-2$
suffices. Two points are always present and two always
absent. Match these in pairs. Prepending one exchange and
appending the other would give complementary outer ends.
One of those ends has the path color, so one exchange extends
the path. For a sufficient version **without** antipodality,
fix one point in and one out. It would suffice that every
two-coloring of the $a$-sets on $2a$ points, $a=m-1$,
has a monochromatic geodesic of length $a-1$.

## Why mere connectivity in a smaller layer fails

A tempting stronger shortcut asks for a full monochromatic
geodesic on a smaller balanced layer once a monochromatic
component there contains complementary sets. This fails
even with a path only one step longer than a geodesic.

Take five-sets on the digits $0$ through $9$, let
$A=01234$, $B=56789$, and call $|X\cap B|$ the level of
$X$. Color $A,B$ red. At level one color only $12345$
red. At level three color only $04567$ red. Color levels
two and four opposite to the colors of the complementary
sets at levels three and one, respectively. There is a red path
$$
 01234,\quad12345,\quad23456,\quad03456,\quad04567,\quad
 05678,\quad56789 .
$$
The only same-colored complementary pair is $A,B$. On
a geodesic between them, 0 cannot be absent at level one
and present at level three. Thus no monochromatic geodesic
reaches a complement anywhere in this layer. The example
concerns unrestricted colors in a smaller layer. It
preserves neither the antipodality nor the additional
choice of an unused exchange in the original question.
