# Excluding nine points in the two repeated blocks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In the [five-point complement problem](five-outside.md#result),
**at every robust pair and for every assignment, both repeated
blocks have size five**. The two repeated names thus occur just
once each on the inside ground with the pair added. Smaller totals
than nine are excluded by [the cube of signs](active-cube.md#result).
We exclude nine here.

Suppose otherwise, with notation as in the
[neighboring-pair theorem](adjacent-pairs.md#theorem).
At the robust pair $P=ab$ the two blocks are $A,B$ of sizes four
and five, $V=A\cup B$, $F=V\cup P$. The other three outside
points form $J$. Write $L$ for the $p-2$ names of $C$ other than
the two repeats. A crossing pair joins $a$ or $b$ to a point of $J$.
Call it weak if its exceptional triples have at least two common
points, including the case of no triples. Every other crossing pair
is robust, has the same two repeats and has the **same exceptional
name** as $P$ by the neighboring-pair theorem.

## Two disjoint robust crossing pairs are impossible

Each robust crossing pair $Q$ has the following property. Its
triples cannot all contain edges of a matching in $D$. Indeed,
on the ground $D\cup P\cup Q$ prescribe that matching and the
three outside points consecutively with $Q$ at the ends.
Suppress both repeated names by one edge each inside the intersections
of the corresponding blocks at $P,Q$. These two disjoint
intersections each have size at least three. Each cut is crossed
by at most its size in matching edges, so the
[linear forest lemma](five.md#a-general-cycle-lemma) applies.
Only $p-2$ names remain where Schrijver requires $p-1$.

Consequently there are two exceptional triples of $Q$ meeting
in just one point. Suppose no two meet in just one point. Then
nonempty intersection is transitive on these triples. Indeed if
$U,V$ meet and $V,W$ meet, both intersections have size at least
two. They overlap inside $V$, so $U,W$ meet and by hypothesis
also meet in at least two points. Each component thus has a common pair
or is contained in four points, by the [elementary classification](one-fourteen.md#two-configurations-of-exceptions).
It is hit by one edge or by a matching of two edges on those four
points. Components have disjoint supports, giving the forbidden
matching.

Suppose a second robust crossing pair $Q'$ is disjoint from $Q$.
All its exceptional triples must meet both of the triples just
found, say $ijk,ist$, since the exceptional name is the same.
On $D\cup P\cup Q'$ prescribe the three outside points in a path
with $Q'$ at its ends, extending the path by $i,j$ at opposite ends.
Every stable exceptional triple at $Q'$ must then contain $k$ and
one of $s,t$. Prescribe the path $s,k,t$ to block these too.

The two common repeated names can still be suppressed. For the
name on $A$ take one edge in its block at $P$ and one in its block
at $Q'$. Each has size at least four and at most four, then five,
edges cross the respective cuts before these choices. For the name
on $B$ take one edge in its $Q'$ block. This block is contained in
$B$ since the name occurs on $B$ itself. It has size at least four
and is disjoint from both preceding blocks. The cycle lemma applies
at each step. This again leaves too few names.

## Which pairs of a block can lose a free name?

Fix an occurrence in $D$ of the name on $A$. It consists of $A$
and one other point. Choose $b_0\in B$ to be that point if it
is in $B$, and arbitrarily otherwise. Write $B_0=B-b_0$.

In either four-set $X=A,B_0$ call an edge bad if some free name
is absent on the admissible five-sets of $F$ avoiding the edge.
Admissible here means containing none of $A,B,P$ in full.
Label each bad edge by such a name. For each label the edges form
a [matching](active-paths.md#deleting-a-free-name-at-nine-block-points).
Only two labels are possible on $X$, since an admissible five-set
avoiding all of $X$ exists. For $A$ take four points of $B$ with
$a$, and for $B_0$ take three points of $A$ with $b_0,a$.

**There are at most two bad edges on each four-set.**
Three would include a path $i,j,k,l$ whose end edges have one
label $u$ and middle edge has a second label $v$. Take $i,j,a$
with any two points of $V\setminus X$. This set is admissible
and cannot have name $u$ since it avoids $kl$. It cannot have
the third free name either. That name is forced on the disjoint
set consisting of $l,b$ and the remaining three points of
$V\setminus X$, which avoids $ij,jk$ and is admissible. Thus
the first set has name $v$. Reversing the path and exchanging
$a,b$ shows that $k,l,b$ with any two points of $V\setminus X$
also has name $v$. These choices can be disjoint.

**The two four-sets cannot both have adjacent bad edges.**
If $A$ has two, their labels are different. A third label on
$B_0$ is impossible. The union of its edge with those two edges
leaves one point of $A$ and three points of $B$, forming an
admissible set with $a$ but no available name. So if $B_0$ also
has adjacent bad edges, it has the same two labels. Then $B_0+a$
and any three points of $A$ with $b_0,b$ are disjoint and both
require the remaining name.

## A robust crossing pair forces its neighbor

Suppose $Q=ac$ is robust. We claim $bc$ is robust too. Suppose
instead that it is weak.

For every good edge $K$ in $A$ or $B_0$, the ground
$(D\setminus K)\cup P$ sees all of $L$, using the
[singleton test](active-paths.md#a-test-on-at-most-twelve-points).
It sees the other block's name by the choice of $b_0$ and the
exceptional name at $P$ by [avoidance of any two points](adjacent-pairs.md#agreement-of-the-exceptional-names).
It already sees $p$ names. Adding $c$ still gives just $m-4$
points. In particular, a set consisting of $bc$ with a triple
of $D$ can use the name on $A$ only if its triple hits every good
edge of $A$. The corresponding statement holds for $B_0$ and the
name on $B$.

For each $X=A,B_0$, prescribe a path through $X$ including every
pair complementary in $X$ to a bad edge. There are at most two
such prescriptions. A stable set meets $X$ in at most two points.
It cannot hit every good edge of $X$. Indeed if it misses three
points those three contain a good edge, and if it misses just two
which form a bad edge, its other two are consecutive. Thus a stable
set using $bc$ loses both repeated names.

The path on each four-set also suppresses the corresponding name
on $D\cup P$ and $D\cup Q$, since the block at $Q$ meets $X$
in at least three points. For $X=A$ this follows from the common
occurrence on $D$, and for $B_0$ from containment of the other
block in $B$.

Prescribe $b,a,c$ consecutively, leaving only $bc$ as a possible
outside pair. If $G_{bc}$ is nonempty, extend this path at $b$
by a point common to all its triples. Such a point can be chosen
available. Within either four-set any specified point can be made
an endpoint of its path, except possibly the middle of two prescribed
adjacent edges. In fact two prescribed disjoint edges can be joined
at the ends of our choice, and for two adjacent edges we can attach
the fourth point at either end. Complementary edges to adjacent
edges are adjacent. Thus at most one point overall is unavailable,
while there are at least two common points. The resulting prescriptions
form a linear forest and suppress every exception. This contradicts
Schrijver on $D\cup\{a,b,c\}$, proving the claim.

## The final four crossing pairs

Thus for each $c\in J$ either both $ac,bc$ are robust or both
are weak. At most one $c$ gives robust pairs, since two would
give disjoint robust crossing pairs. Take two others $c,d'$.
All four edges between $\{a,b\}$ and $\{c,d'\}$ are weak.

Choose for each a label common to all its exceptional triples,
arbitrarily if empty. We can give opposite edges $ac,bd'$
different labels and likewise $ad',bc$, since each has at least
two choices. This is impossible by the
[two cyclic prescriptions](five-outside.md#labeling-the-ten-pairs).
They use just the labels on those four edges. For the first
prescription put $a,b,c,d'$ in order between the first two labels.
The only other possible outside pair avoiding the fifth outside
point is $ad'$. Reversing the roles of the endpoints of both
opposite pairs gives the same restriction on $bc$. Thus all four
labels are distinct. Prescribe $ab,cd'$ and join each outside
point to a distinct incident label cyclically around the four
crossing edges. No stable exception can avoid the fifth outside
point, contradicting the [disjoint pair test](six-outside.md#forcing-a-triple).

## One mark at fifteen

In every disjointness coloring of the five-sets of fourteen ordinary
points some ten points see at least **six** names. Indeed the
[thirteen-point local theorem](one-fourteen.md#theorem) on deletion
of a point gives nine points seeing at least five. If every ten
see at most five, take these nine as $D$. The
[existence of a robust pair](five-outside.md#result) and the
theorem above require ten points in $D$.

Equivalently, at order fifteen the price of
$1+w\mathbf1_{x\in S}$ is **$7+w$** for every integer $w\ge0$.
The [same reduction](six-outside.md#consequence-for-one-marked-point)
shows that at a first failure of the general one-mark bound every
robust pair on every saturated $D$ has two five-point blocks.
