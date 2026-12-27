# Splitting a rainbow component by its exchanged points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The reduction

On $2r+3$ points $U$ take a nonempty family $\mathcal R$ of
$r$-sets. At each $A\in\mathcal R$ partition its complement into
three nonempty parts $P_i(A)$ indexed by colors. Every choice
$t_i\in P_i(A)$ must give a transition to
$$
 B=U\setminus(A\cup\{t_1,t_2,t_3\})\in\mathcal R,
 \qquad t_i\in P_i(B).
$$
Assume the transition graph is connected and contains an odd cycle.
The [private-face theorem](Private-Interlacing.md#the-theorem-in-every-rank)
supplies such a component when every missed $(r+1)$-set of a
partial proper three-coloring on $2r+4$ points has a private face.
Here $U$ omits the spare point of that component. Each vertex
accounts for one distinct miss.

Join two points in the **exchange graph** if some $P_i(A)$
contains both. They can be exchanged between two neighbors of
$A$ by varying just the $i$th choice. Write $D_2(k)$ for the
minimum number of missed $k$-sets in a partial proper two-coloring
on $2k+1$ points. Disjoint colored sets must have different colors.

**If the exchange graph is disconnected**, there is a block $S$
of size $2p+1$ for some $0\le p\le r$. The system is a product
of the whole $p$-layer on $S$ and a reversible two-color system
on the remaining points. In particular
$$
           |\mathcal R|\ge \binom{2p+1}p D_2(r-p+1).          \tag{1}
$$
At $r=4$ this gives **at least 90**, with equality only for
the whole product on blocks of sizes $5,3,3$, taking $2,1,1$
points respectively. There is no bound on profile variation in
this result.

For systems from an actual coloring there is another consequence.
To improve on 90 with private faces, take any component of odd
parity. Then **each color must share at least two points** with
the other colors. A shared point has that color at one vertex
and a different color at another.

## The independent block

Let $S_i=\bigcup_A P_i(A)$. Each $S_i$ lies in one component
of the exchange graph since the two parts of color $i$ at the
ends of any transition overlap at $t_i$. The three supports
cover $U$ since the ends of a transition are disjoint. So for a
disconnected exchange graph some $S=S_i$ is disjoint from both
other supports. Then $P_i(A)=S\setminus A$, and on each transition
$$
               |A\cap S|+|B\cap S|=|S|-1.
$$
The odd cycle and connectedness force the common value
$p=(|S|-1)/2$ for $|A\cap S|$.

Write $W=U\setminus S$, $s=r-p$ and $A=E\cup Y$ with
$E\subseteq S$, $Y\subseteq W$. For $e\in E$, $t_i\in S\setminus E$,
make a transition choosing $t_i$ and come back using $e$ in
its place. This gives $(E-e+t_i)\cup Y$. The other two choices
keep their colors at this new vertex. As those choices were
arbitrary, the whole partition on $W\setminus Y$ is unchanged.
Iterating proves
$$
              \mathcal R=\binom Sp\times\mathcal Y
$$
with well-defined two-color choices at each $Y\in\mathcal Y$.
Projecting transitions gives exactly the two-color rule on these
$s$-sets of the $2s+2$ points of $W$. The projected graph is
connected and has an odd closed walk.

If all supports are disjoint one can repeat the exchange argument
in every block to get the whole product. Equivalently, it suffices
that at every $A$, each point of $A$ has a fixed color at the
neighbors of $A$. Indeed use these colors to extend the partition
at $A$ to all of $U$. Along a transition the extended partitions
agree on both endpoints by definition, and on the remaining three
points by reversibility.

## Integrating the two colors

We show $|\mathcal Y|\ge D_2(s+1)$. For $s=0$ this is immediate.
For $s>0$ denote the two colors by $0,1$, writing $c_Y(u)$ for
the color of $u$ at $Y$. On the Johnson graph of $(s+1)$-sets
of $W$ give an edge $Y+u,Y+v$ the bit
$$
  d(Y+u,Y+v)=
   \begin{cases}
    c_Y(u)+c_Y(v)\pmod2 &Y\in\mathcal Y,\\
    0 &Y\notin\mathcal Y.
   \end{cases}
$$
Edges of bit one map to edges of bit one under complementation
by reversibility. Thus complementation preserves all bits.
Every triangle with a common $s$-set has even sum by definition.
All other triangles have a common $(s+2)$-set as union and the
same conclusion follows by complementation.

Hence $d(X,X')=f(X)+f(X')$ for a function $f$ modulo two.
Indeed the [Johnson triangle reduction](Rainbow-Fans.md#existence-off-a-point)
works for any rank. In a closed walk replace edges in the
outermost distance layer from a base vertex by two edges via a
common neighbor one layer closer. Eliminate each remaining outer
vertex by triangles through it, since the neighbors one layer
closer form a connected graph. This proves zero sum on all
closed walks, so one may integrate along paths.

The sum $f(X)+f(W\setminus X)$ is constant, say $\alpha$, by
complement invariance and connectedness. At each $Y\in\mathcal Y$
we have
$$
                  f(Y+u)=c_Y(u)+\varepsilon_Y.
$$
On a transition $Y,Y'$ with chosen $u,v$ the sites $Y+u,Y'+v$
are complementary and the two chosen colors differ. Hence
$\alpha=1+\varepsilon_Y+\varepsilon_{Y'}$. The odd closed walk
forces $\alpha=1$, and all the $\varepsilon_Y$ coincide.

Adjoin a point $z$ to $W$. Color all $(s+1)$-sets in $W$ by $f$.
For each $s$-set $Y\notin\mathcal Y$, assign $z+Y$ the common
color $f(Y+u)$ of its ordinary extensions. Every ordinary site
disjoint from $z+Y$ has complement in $W$ of the form $Y+u$,
so has the opposite color. Ordinary sites disjoint from one
another are complementary, and sites through $z$ all meet.
This is a proper partial two-coloring with misses exactly
$z+Y$ for $Y\in\mathcal Y$, proving (1).

## The sharp value in rank five

For $r=4$ the five alternatives in (1) are

| $p$ | $D_2(5-p)$ | Lower bound |
|---:|---:|---:|
| 0 | [100](Opposite-Shifts.md#theorem) | 100 |
| 1 | [30](Nine-Inverse.md#the-classification) | 90 |
| 2 | [9](Odd-Split.md#equality-on-seven-points) | 90 |
| 3 | 3 | 105 |
| 4 | 1 | 126 |

For edges on five points each intersecting family lies in a
star or triangle. Two stars overlap when full and their union
can attain seven. The singleton case is immediate.

At equality every miss in the integrated two-coloring contains
$z$. In the nine-point classification the centered case is
excluded since all sites made of two leaves and two of the five
other noncentral points are misses. In the triangle case the
misses consist of one triangle point and an unchosen triple
among the remaining six points. Hence $z$ is outside the triangle
and the ten unchosen triples are exactly those through $z$.
Removing $z$ gives the product of the one-layer on three points
and the two-layer on five. On seven points the centered case
again has no common point in the misses. The two triangles
leave the spare $z$ and give the product of two one-layers on
three points. In both cases the ordinary coloring is by strict
majorities on the two remaining blocks. Since $\varepsilon_Y$
is constant, the original two parts follow those blocks up to a
single permutation. Restoring $S$ proves the stated equality
description. Conversely the full product has reversible choices.
In each block of size $2a+1$ take intervals of length $a$ in
cyclic order, moving by $a$ each step. These odd closed walks
give one in the product by repeating to a common odd length.

## A point cannot separate the colors

Here assume also that the labels $i$ on the sets $A+t_i$ are
consistent with a partial proper coloring. Suppose $x$ is the
only possible shared point between two nonempty groups of colors
$I,J$. That is, the unions of the corresponding supports intersect
at most in $x$. We prove that even $x$ cannot be shared.

For $A$ containing $x$, consider all the choices $T=(t_i)_i$
at $A$ and let $g(T)$ be the color of $x$ at the resulting
neighbor $B$. Suppose $g(T)=i\in I$. Returning from $B$ with
$x$ in place of $t_i$ produces $A'=A-x+t_i$, with $x$ of
color $i$ there. For any $j\in J$ and $q\in P_j(A)$, the color
of $q$ at $A'$ must be $i$ or $j$. Indeed choose a transition at
$A$ with $t_i,q$ in the indicated positions. At its endpoint
$B'$ the witness $B'+t_\ell$ for the third color $\ell$ is
disjoint from $A'+q$. As $q\ne x$ belongs to a support in $J$,
only $j$ is possible.

Consequently $g(T)=i$ persists under arbitrary changes of the
$J$ choices. To see it, use at $A'$ the choices $x$ in place of
$t_i$, the unchanged other choices in $I$, and the new choices
in $J$. This reaches exactly the new neighbor of $A$ and gives
$x$ color $i$ there. Symmetrically, if $g$ takes a value in $J$,
that value persists under all changes of the $I$ choices.
These two sets of choices would intersect. Thus $g$ lies entirely
in one group for each $A$ containing $x$.

Give such vertices $A$ the resulting group, and vertices avoiding
$x$ the group of the color of $x$ there. This group agrees across
each transition, by construction or because $x$ is one of the
three chosen points. Connectedness makes it constant, proving the
claim.
