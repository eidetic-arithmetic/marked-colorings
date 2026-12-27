# Paths of triples lift to a tree

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let a family of active sets be closed under taking subsets.
Give each active triple $D$ a set $M(D)$ of $d\ge1$ names.
For each active pair $F$, suppose the names on **all** active
triples avoiding $F$ belong to a fixed list $K(F)$ of size $d+1$.

Take a path from an ordered pair of disjoint active triples to
its reversal. A step changes one triple through an active four-set
$X$ containing its old and new positions and avoiding the stationary
triple $B$. We only consider four-sets used in these steps.

Whenever the four triples in $X$ have more than one value, the
union of their values is a set $K_X$ of size $d+1$. Indeed
$K_X=K(F)$ for every pair $F\subset B$. Call this a varying step.
This includes a step whose two endpoints agree in value if some
other triple of $X$ has a different value.

**All distinct $K_X$ of varying steps have a common $d$-subset**
if there are any. Thus the bipartite incidence graph of these
lists and their $d$-subsets is a tree. In particular follow the
first triple along the path, then the second along the same path.
Each change of value goes through the corresponding $K_X$.
The resulting closed walk reduces to a point by backtracks.

If there are two or more distinct lists, at some position the
two triples simultaneously have the common $d$-subset as value.
This last assertion would in general fail with only one list.

The result applies to any one of the ten marked-pair columns
in [the five-mark problem](five-blocks.md#pairs-that-exclude-one-label),
with $d=w_i+w_j+1$. It needs no compatibility between columns.

## Intersections of lists

For any varying step $(X,B)$,
$$
              |D\cap B|\le1\quad\Longrightarrow\quad M(D)\subset K_X
                                                               \tag{1}
$$
by taking a pair in $B$ avoiding $D$. For two different lists
$K_X,K_{X'}$, the stationary triples $B,B'$ meet in at most one
point. Otherwise $X'$ avoids two points of $B$ and (1) places
all its values in $K_X$. In particular
$$
             M(B)\subset K_{X'}\qquad(K_{X'}\ne K_X).         \tag{2}
$$

With just two distinct lists they share a $d$-subset. Indeed
follow one position round the doubled path, using reversal of
positions on the second half. Each list occurs, and at consecutive
different lists in the sequence of varying steps the intervening
triple value belongs to both.

With at least three lists, each two share a $d$-subset by (2)
on a third list. Four or more lists have a common $d$-subset:
each three must have one by (2) on a fourth, and the first two
fix it. With three lists the only other possibility is
$$
            P\cup\{b,c\},\qquad P\cup\{a,c\},\qquad
            P\cup\{a,b\},\qquad |P|=d-1 .                     \tag{3}
$$
Indeed the third must omit an element of the first two's
intersection and include both of their differences.

## What a triangle of lists would imply

Suppose (3). Index the three lists by their missing label
$i\in\{a,b,c\}$. Call a stationary triple in a varying step of
index $i$ a root of index $i$. By (2) its value is $P\cup\{i\}$.
There may be several roots of an index. Use $i,j,k$ for the
three labels in any order.

Every triple in a used four-set has some label among its names.
This holds at a varying step for all four triples and for the
stationary triple. At other steps all four values agree with
the moving value, so the assertion propagates along the path
in both directions. Every triple appearing in either position
does move at some point because the path exchanges positions.

By (1), every triple with label $i$ among its names meets
**every** root of index $i$ in at least two points. Thus disjoint
triples have no label in common. A four-set $X_i$ used opposite
a root $B_i$ at a varying step of index $i$ satisfies, for any
choices of roots $B_j,B_k$,
$$
       |X_i\cap B_j|, |X_i\cap B_k|\ge2,\qquad
       X_i\subseteq B_j\cup B_k .                               \tag{4}
$$
Both labels occur on the four-set. If it also had a point
outside the union, the roots $B_j,B_k$ would have to share a
point and $X_i$ would use that point and one further point of
each. Deleting the shared point would leave a triple with
neither possible label.

Call a used four-set constant if all its values agree. **At
most one label occurs on constant four-sets.** Otherwise let
$H_i,H_j$ be constant four-sets carrying distinct labels $i,j$,
allowing the same four-set twice. Any pair $F$ in $X_k$ avoids
$B_k$, so $K(F)$ contains $P\cup\{k\}$. It cannot also contain
$i,j$. Thus $F$ must lie entirely in $H_i$ or entirely in $H_j$,
since otherwise a triple avoiding it is available in each.
If all pairs of $X_k$ lie in these two sets then $X_k$ lies
in one of them. Indeed a point outside each, if the two points
are distinct, gives an uncovered pair, and a point outside both
does so as well. This contradicts variation.

## The exchange forces disjoint roots of every two indices

Choose one of its labels consistently for each triple, for
example the first in a fixed order. The ordered pair of labels
walks on the hexagon of ordered distinct labels, whose edges
change one entry. Exchanging the positions rotates this hexagon
halfway. Append the path with positions exchanged. The resulting
walk has nonzero winding: its directed displacement is twice
an integer congruent to three modulo six. Thus it passes through
each vertex using its two different edges successively, ignoring
stationary steps. For example lift the steps to $0,\pm1$ on the
integers and use the first passage beyond a given integer in
the repeated walk.

Fix distinct labels $i,j$. Consider a passage through $(i,j)$.
One comes in by moving one position and leaves by moving the
other. Read in either direction so the incoming move ends at
a label absent on constant four-sets, say $i$ after permuting
the two positions if necessary. Take the last actual move of
this position up to the outgoing change of label of the other
position. This last move ends at label $i$ with partner labeled
$j$, so it uses a varying step whose stationary triple is a
root of index $j$. Its resulting triple stays fixed until the
outgoing change and is then a root of index $i$. These two
roots are disjoint.

## No root misses roots of both other indices

Suppose $B_i$ avoids $B_j,B_k$. Every used four-set containing
$B_i$ is constant with value $P\cup\{i\}$. Indeed all its
triples meet each of $B_j,B_k$ in at most one point and all
values on the path and its used four-sets are $d$-subsets of
$P\cup\{a,b,c\}$, by the same propagation as above. Fix one
such $H_i=B_i+z$.

If $B_j,B_k$ are disjoint the same argument gives another
constant four-set of a different label, impossible. So write
$B_j=p+Q_j,B_k=p+Q_k$ with disjoint pairs $Q_j,Q_k$.
Any used four-set containing $B_j$ is $B_j+s$ with $s\in Q_k$:
it cannot be constant, and a label other than $j$ requires
two points of $B_k$. Likewise some $B_k+t$ with $t\in Q_j$
is used.

By (4), $X_j$ consists of a pair of $B_i$ and the pair $Q_k$,
using the varying step with stationary triple $B_j$.
For $y\in Q_k\setminus\{z\}$ and $x\in X_j\cap B_i$, the pair
$xy$ misses $B_j$ and some triple of $H_i$. So $K(xy)$ already
contains $P\cup\{i,j\}$. Every triple carrying $k$ within
$B_j\cup B_k$ must contain $y$. The analogous assertion holds
for $j$ and $Q_j\setminus\{z\}$.

Say $z\notin Q_j$ by symmetry. Then every $j$ triple in that
union uses all of $Q_j$. In $B_j+s$, either triple consisting
of $p,s$ and one point of $Q_j$ must therefore carry $k$.
It meets $Q_k$ only in $s$. Thus $Q_k\setminus\{z\}\subseteq
\{s\}$, and since $Q_k$ has size two, $Q_k=\{s,z\}$.
But in $B_k+t$ the triple $\{p,z,t\}$
can carry neither $k$ (it misses $s$) nor $j$ (it misses part
of $Q_j$), and it misses $B_i$. This proves the assertion.

## The last three disjointness requirements

Take disjoint roots $B_i,B_j$. Every root $B_k$ meets each in
exactly one point by the preceding result and (1). Write
$B_k=\{u,v,t\}$ with $u\in B_i$, $v\in B_j$. By (4) and
disjointness from $B_i$,
$$
                         X_i=B_j+t .
$$
Thus $t$ is fixed for all roots of index $k$.

Choose a root $B'_j$ disjoint from a root $B'_k$, and let
$v'$ be the point of $B_j$ in $B'_k$. Since $B'_j$ meets
$B_j$ in at least two points and avoids $v',t$, we have
$X_i\cap B'_j=B_j-v'$. If $v\ne v'$, the triple $X_i-v$
meets each of $B_k,B'_j$ in at most one point. It can have
neither possible label. Thus $v$ is fixed, and by symmetry
using disjoint roots of indices $i,k$, so is $u$. There is
just one root of index $k$. It would have to miss roots of
both other indices, which was excluded. This rules out (3).

## A simultaneous value

Let $P_0$ be the common $d$-subset when at least two lists
occur. Every value in a position lies in one of these lists,
by considering a varying step and propagating along the path.
Record the value as zero when it equals $P_0$, otherwise by
the unique name in it outside $P_0$. A step cannot change
one nonzero record directly to a different nonzero record.
Two positions cannot have the same nonzero record, since both
would meet the stationary triple of a different list in at
least two points by (1).

With at least three lists, every varying step has stationary
record zero by (2). Unless $(0,0)$ is reached, the position of
the zero could never change, contrary to reversal. With just
two lists, write $x,y$ for their extra names. Avoiding $(0,0)$
would confine the walk to
$$
                  (x,0),\ (x,y),\ (0,y)
$$
or to the three reversed states. Again reversal is impossible.
This proves the last assertion.
