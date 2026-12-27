# One color separated in the complements of active misses

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

On $2k+2$ points, $k\ge2$, partially color the $k$-sets with
three colors, with different colors on disjoint sites. Suppose
that the misses are pairwise intersecting and every $(k+1)$-set
contains a colored site.

Use the [active misses and reversible moves](Monochrome-Swaps.md#an-odd-walk-before-assuming-monochromatic-swaps).
In detail, a miss $C$ is active if the edges of its complement,
colored according to the complementary $k$-sets there, have a
rainbow triangle. Then on $C+t$ every colored site has the same
color $c_C(t)$. Write $P_j(C)$ for its exterior color parts.
Choose a connected component of states $(C,T)$, with
$T=\{t_1,t_2,t_3\}$ a transversal of the three parts, containing
a closed walk with an odd number of crossings. Such a component
exists by the linked parity proof. It contains all choices of
$T$ for each of its members $C$.

In this component form the supports
$$
                       H_j=\bigcup_C P_j(C).
$$
Let $D_2(q)$ be the minimum misses in a partial proper two-coloring
of the $q$-sets on $2q+1$ points. We prove that if
$$
                    |H_1\cap(H_2\cup H_3)|\le1,                  \tag{1}
$$
then the number of misses is at least
$$
              \min_{0\le p\le k-1}\binom{2p+1}p D_2(k-p).      \tag{2}
$$
The color singled out can be any of the three. At $k=5$
the [five terms](Exchange-Blocks.md#the-sharp-value-in-rank-five)
are $100,90,90,105,126$. In particular any improvement on 90
under the intersection and coverage assumptions needs at
least two shared points **for each color** in every such
component. No private-face hypothesis or monochromatic swap
hypothesis is used.

We first show that a single shared point is impossible in this
component. This gives a fixed block for color 1. There are two
ways the rank can split according to where the crossings take
place, both yielding (2).

## Two groups of swaps

Use the two groups of colors $\{1\}$ and $\{2,3\}$. At a state
$(C,T)$ write $B$ for the complement of $C\cup T$. The sites
$B+t_j$ have colors $j$. At $x\in C$, if $B+x$ is missed, cross
to $(B+x,T)$. Otherwise if $B+x$ has color $j$, swap $x\to t_j$,
replacing $x$ in $C$ by $t_j$ and $t_j$ in $T$ by $x$. In the
new state $B$ is unchanged. We count only swaps realized by
these moves.

**At each $C,x$ all swaps have colors in the same group.**
Indeed the color of the swap is the new exterior color of
$x$. Thus a failure requires $x$ itself to be the shared
point of (1). Suppose a swap $x\to t_1$ is realized, giving
$D=C-x+t_1$. For every $u\in P_j(C)$ with $j=2$ or $3$,
the complement of $C\cup\{t_1,u\}$ has the third color, by
disjointness from colored sites on $C+t_1,C+u$. This site
also avoids $D+u$, ruling out the third color there. By (1)
$u$ cannot change to color 1, so $c_D(u)=j$. This realizes
the swap for every choice of the other two representatives,
by reversing from $D$.

If a swap $x\to t_2$ were also realized with representatives
$t_2,t_3$ in the second group, it stays realized on changing
the first representative to $t_1$. Indeed at the new endpoint
$t_1$ has color 1 by (1). Reversing gives the claimed
realization. This contradicts uniqueness of the move at $x$
for fixed representatives. Color 3 works the same way.

**A swap stays realized on changing the representatives of the
other group.** For a first-group swap to $t_1$, the site $B+x$
after a change must still be colored, since it is disjoint
from the miss $C-x+t_1$. Thus the first assertion forces
the same swap. For a second-group swap to $t_2$, changing
$t_1$ similarly forces some second-group swap. It cannot
change to a swap to $t_3$. Indeed the $(k+1)$-set
$(C-x)+t_2+t_3$ would have color 3 by the first swap's
endpoint, and color 2 by the new endpoint. The same reasoning
applies to a swap to $t_3$.

Consequently every swap preserves all exterior parts of the
other group, by varying their representatives and applying the
same fact in reverse. Swaps in different groups commute. Choose
a transversal realizing both, possible by their independence.
They use different deleted points by the first assertion, and
either swap keeps $B$ and the witness for the other unchanged.
Thus after one swap all moves in the other group remain available
with the same representatives in that group. Reversal gives
the converse.

## The two factors

In a connected component $J$ under swaps alone, let the support
of each group be the union of its exterior parts over $J$.
The supports are disjoint. From a base member the swaps of
each group on any path may be grouped together in either order,
and the two groups' paths can be combined arbitrarily by
commutation. A point attainable in both exterior groups would
therefore appear in both simultaneously. This also proves that
the intersections of the members with the two supports vary
independently. The exterior colors in either group depend only
on the factor in its own support. All points $R$ outside both
supports belong to every member of $J$.

Call a point of $C$ variable at $C$ if it swaps for some
transversals and crosses for others. Such a point lies in
its swap group's support. A point in a group's support which
ever crosses while interior implies that group has a variable
point somewhere in $J$. Indeed if it has no swaps there, follow
a path to a member where it is exterior. At the first member
where it can swap, the preceding move was at another point
and kept $B$ unchanged. The point can therefore still cross
for that choice of representatives.

**At most one group has a variable point in $J$.** Otherwise
by independence take $x,z$ variable at the same member, with
$x$ in the first group and $z$ in the second. Choose the
first representative giving a crossing at $x$, but with
another choice giving a swap. Choose the other two giving
a crossing at $z$, but with a change of one giving a swap.
Such a boundary between the choices exists by connectedness
under single changes.

Now $B+x,B+z$ are missed and differ by a realized swap.
Indeed $B$ sees all three colors at its extensions by $T$.
In general any two missed extensions $B+x,B+z$ at such a
$B$ are related by a swap. At $B+x$ use $z$ in place of
the representative of its color. The new small side extends
by $x$ to a colored site of that color, by disjointness
from $B+z$ and the other two witnesses.

Changing $t_1$ to the choice $u$ giving a swap at $x$ makes
$B-u+t_1+x$ colored, while $B-u+t_1+z$ stays missed. Thus
$u\to t_1$ is a realized swap at $B+z$ but cannot occur at
$B+x$. For the realization, cross at $z$ before and after the
change. The two resulting members use the same small side
$C-z$ and $(C-z)+u$ has color 1. Since second-group moves
preserve first-group swaps, the swap joining $B+z,B+x$ must
be in the first group. Changing the representative that
controls $z$ proves it must be in the second group too.

If a group has a variable point, distinguish that group and
assign $R$ to its block. Every point in the other block
always swaps when interior. If neither group has a variable
point, all crossings are at points of $R$. On the chosen
connected component there must be some crossing from $J$,
so in this case $R$ is nonempty.

To assign $R$ in the latter case, first note that all
crossings from $J$ go to one swap component. Varying a
representative changes the opposite endpoint by a swap, as
in the preceding argument. Swapping at the original member
can keep the representatives adjusted so that $B$ stays
fixed. Changing the shared point within $R$ also gives a swap
at the opposite end since $B$ sees all three colors.

* If $|R|\ge2$, after crossing at $x\in R$, the point $x$
  can cross back or swap with another point of $R$. Thus the
  opposite component has a variable point. Assign its
  distinguished group to $J$ too, including $R$ in that block.
* If $R=\{x\}$, the opposite member $B+x$ also has $x$ as
  its only crossing point for all choices. In fact the other
  extensions of $B$ are colored, so $x$ must always cross.
  Every choice at $B+x$ thus crosses back to a member of $J$,
  since varying the representatives changes that member by
  swaps. For any such crossing, the opposite small side
  $C-x$ has only one missed extension, since otherwise $x$
  could swap in $J$. Hence no other crossing is possible.
  This argument persists through swaps at $B+x$ by keeping
  its small side fixed during a swap, so these two components
  are closed under all moves. Use the first group as distinguished
  throughout, assigning $x$ to it at both ends.

## A change of group needs three shared points

At a crossing $C=A+x,D=B+x$ with representatives $T$, put
$$
 L=\{z\in C:B+z\text{ missed}\},\qquad
 M=\{w\in B:A+w\text{ missed}\}.
$$
The crossing points $L$ are in the distinguished block at
$C$, and $M+x$ in the distinguished block at $D$. As $A$ and
$B$ each see three colors among their extensions by $T$, $x$
can swap at $C$ with each point of $M$ and at $D$ with each
point of $L-x$. For $z\in C\setminus L$ the color at $B+z$
is the swap color at $C$ and the exterior color at $D$, so
its group stays fixed. The reverse statement holds on
$B\setminus M$ and the representatives keep their colors.

Thus if the distinguished group changes, exactly $L\cup M$
changes block. This set is fixed as long as the two swap
components are fixed. Within it the shared point can be
exchanged with any point on either exclusive side, keeping
the two components fixed, using the swaps just noted. If
$|L|\ge2$ and $|M|\ge1$, all its points can therefore occur
as exterior points at either end. They give at least three
shared points, violating (1).

If $M$ is empty, all of $L$ lies in $C$, and every point
of $L$ has no swaps there. Indeed take it as shared point
instead of $x$, keeping the same $T$. The set $L$ stays the
same and hence $M$ is still empty, so the small side after
deleting this shared point has only one missed extension.
Changing representatives at $C$ still gives a crossing at
$x$, to the same opposite component. Thus $L\cup M$ stays
fixed, and since it lies entirely in $C$ we still have
$M=\varnothing$. A swap at $C$ keeps the small side $B$
fixed, so it preserves these statements too. By connectedness
$L$ is exactly the common set of the component, and every
other interior point always swaps. The assignment rule in
the preceding section gives the same distinguished group at
both ends, a contradiction. The case $|L|=1$ follows by
reversal.

We have proved that the blocks and the distinguished group
are fixed throughout the state component. Write $S$ for the
first block and $W$ for the second. Then $P_1(C)=S\setminus C$
everywhere. In particular a single shared point is impossible.

## Crossings in the second block

Along a crossing the numbers of points taken from $S$ sum to
$|S|-1$, since the shared point lies in $W$. Swaps preserve
this number. The odd walk and connectedness force a constant
$p$ with $|S|=2p+1$. Put $s=k-p$, so $|W|=2s+1$ and $s\ge1$.
Every intersection with $S$ can be exchanged freely, since
a first-group interior point always swaps to the chosen
representative. Thus the family of active misses in the
component is
$$
                     \binom Sp\times\mathcal Y
$$
for some pairwise intersecting family $\mathcal Y$ of $s$-sets
of $W$. For intersection, choose two disjoint $p$-sets in
$S$. The exterior two-color choices $c_Y$ on $W\setminus Y$
are independent of the first factor. Rename the two colors
as bits.

We prove $|\mathcal Y|\ge D_2(s)$ by integration. Between
the $s$-sets and $(s+1)$-sets of $W$ take the incidence
graph. On the edge $Y,Y+t$ put the bit
$$
 d(Y,Y+t)=g_Y(t)+g_{W\setminus(Y+t)}(t),\qquad
 g_Z(t)=
 \begin{cases}
    c_Z(t)& Z\in\mathcal Y,\\
    0 & Z\notin\mathcal Y.
 \end{cases}
$$
All sums of bits are modulo two.

Give a Johnson edge between $s$-sets the sum of the bits on
the two edges via their union. The sum on a triangle with
common union is zero. For a triangle with vertices $A+t$
where $t$ runs through a triple $T'$ outside the $(s-1)$-set
$A$, put $B=W\setminus(A\cup T')$. Its sum counts the choices
of $Y=A+t$ or $B+t$ in $\mathcal Y$ for which the other two
points of $T'$ have different exterior colors at $Y$.
These choices are paired by the state moves. For example at
$Y=A+t$ take these two points as representatives and move
at $t$. A swap pairs the choice with another one on the
$A$ side, and a crossing pairs it with $B+t$. For a literal
pairing upstairs, fix disjoint $p$-sets $E,F$ in $S$, use $E$
on the $A$ side and $F$ on the $B$ side, and take the remaining
first-block point as representative. Reversibility proves the
pairing. Thus this triangle also has sum zero.

By the [Johnson triangle reduction](Rainbow-Fans.md#existence-off-a-point)
the Johnson edge bits integrate to a function $f$ on the
$s$-sets. It extends to the $(s+1)$-sets with
$d(Y,Y+t)=f(Y)+f(Y+t)$ by using any incident edge to define
the new value. The Johnson edge equations give independence
of the choice. Complementation preserves $d$, so by
connectedness $f(Z)+f(W\setminus Z)$ is constant, say
$\alpha$.

For $Y\in\mathcal Y$ we have $f(Y+t)=f(Y)+c_Y(t)$ since
the complementary $s$-set is disjoint from $Y$. Thus a swap
preserves $f(Y)$, by comparing the two expressions for the
value on the union of the two $s$-sets. Across a crossing
$Y,Y'$ with second-block representatives $u,v$, the sites
$Y+u$ and $Y'+v$ are complementary and these representatives
have different colors. Hence $f(Y)+f(Y')=\alpha+1$. The odd
walk forces $\alpha=1$.

Now on the $s$-sets outside $\mathcal Y$, $f$ is a proper
two-coloring. Indeed for disjoint $Y,Z$ there the edge
$Y,W\setminus Z$ has bit zero, so $f(Y)=1+f(Z)$. This
proves the claim and gives $\binom{2p+1}p D_2(k-p)$ misses.

## Crossings in the first block

In this case the first-block counts sum to $|S|$ along
crossings, so they are constant $b$ with $|S|=2b$ and $b\ge1$.
Put $s=k-b$, so $|W|=2s+2$. In every swap component $J$
the family is a product $Q\times\mathcal Y$, with $Q$ a family
of $b$-sets in $S$ and $\mathcal Y$ a family of $s$-sets in
$W$ carrying the exterior two-color choices. We show these
labeled families on $W$ coincide throughout the chosen
state component.

Fix a crossing out of $J$, with first-block member $E$,
shared point $x\in E$ and first representative $t$.
The opposite first-block member is
$F=(S\setminus(E+t))+x$. For every $Y\in\mathcal Y$ and
every pair $u,v$ representing the two colors at $Y$, the
same crossing is possible and gives the second-block member
$$
                         Y'=W\setminus(Y\cup\{u,v\}).
$$
Indeed crossing at $x$ is determined by failure of the swap
$x\to t$, which is independent of the other factor. All the
resulting endpoints with $F$ belong to one swap component
$J'$. Changing one representative at $Y$ makes one swap
at the opposite endpoint. For a swap in the second factor
at $Y$, choose representatives realizing that swap. With
the representatives updated during the swap, the small side
and hence the endpoint after crossing are unchanged. These
operations connect all the choices by the product description.
The reverse construction from $J'$ covers the entire second
factor there, since every choice at $F$ crosses back and
recovers the same pair of representatives on reversal.

The labels at $Y'$ are determined by $\mathcal Y$ and its
labels. They agree at $u,v$ with the original choices. For
$z\in Y$, consider the state with choices $t,u,v$. The
second-block point $z$ always swaps, and the color of that
swap is its exterior color at the opposite endpoint.
Which of $u,v$ it swaps with can be read off in $\mathcal Y$.
For instance a swap with $u$ occurs exactly when $Y-z+u$
is present with $z,v$ representing the former colors of
$u,v$ respectively. Necessity follows from the swap, and
sufficiency by using those representatives in reverse.
Thus the entire labeled family at $J'$ is determined by
that at $J$, independently of the first-block choices.

This operation on labeled families reverses itself across
the same crossing. The odd walk therefore forces one common
labeled family $\mathcal Y$ throughout. It obeys the
[reversible two-color rule](Exchange-Blocks.md#integrating-the-two-colors).
It has an odd closed walk since a crossing projects to a
transition, a second-block swap to two transitions through
the same opposite member, and a first-block swap keeps $Y$
fixed. The linked integration gives
$|\mathcal Y|\ge D_2(s+1)$, also valid for $s=0$.

Finally, let $Q_*$ collect all the first-block members in
the component. Each occurs with all of $\mathcal Y$. Given
$E\in Q_*$ and any neighbor $E-x+t$, the move at $x$ either
gives that neighbor or crosses to its complement within $S$.
Consequently $Q_*$ together with its complements is closed
under all single exchanges. It covers the full layer, so the
number of misses is at least
$$
          \tfrac12\binom{2b}b D_2(s+1)
                    =\binom{2b-1}{b-1}D_2(k-b+1).
$$
This gives (2) with $p=b-1$ and completes the proof.

## Weaker local tests

The proof of (2) also works with at most **two** shared points
in (1) if it is known separately that at each $C,x$ the
realized swaps all use one group. After proving that assertion
we needed the support bound only to exclude three points
changing block.

There is also a sharpening of the entire
[monochromatic swap theorem](Monochrome-Swaps.md#the-theorem).
In rank five, under the same intersection and coverage
hypotheses, suppose that at every $C,x$ in the chosen
component **the realized swaps all have one color** when
there are any. Then there are at least 90 misses, with no
support bound. Equivalently the colored sites $B+x$, as
$T$ varies at fixed $C,x$, have at most one color.

Here is why the earlier proof works in this form. Use as
lists only the realized swaps and join members by those
swaps alone. Every realized swap $x\to t_i$ works for every
transversal containing $t_i$, since the new small side
extended by $x$ is disjoint from $C-x+t_i$ and the only
possible swap color is $i$. Thus the three individual
colors have the same commutation and product properties as
in that proof. The comparison of partial lists uses only
realized swaps, as verified above in the two-group argument.
In a crossing both small sides $A,B$ see all three colors,
so every pair of missed extensions there is joined by a
realized swap. This gives exactly the same lists of the
shared point used in assigning common points and counting
the transferred layers. All swaps changing representatives
at the opposite endpoint are realized by the crossing rule.
Finally for the balanced layers, the swap-or-complement
alternative holds for every exchange in the distinguished
block with the chosen representative, since that is the
only possible swap color there. This supplies all inputs
to the same finite test and closure argument.
