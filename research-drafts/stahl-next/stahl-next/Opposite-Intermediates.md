# Two extra changes and the opposite intermediates

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Correcting all pairs](Correct-All.md) · [The extra Johnson neighbor](Complete-Fold.md#the-last-square)

## A necessary square on every matching with two extras

Use [the matching hypotheses](Correct-All.md#an-exact-bound-on-one-matching)
1 and 2, **without** the third. Thus the designated lists
have size $2s$ per direction, at most one designation in a
moving pair is in error across both ends of its step, and
a step missing a moving change never changes a nonmoving
designation. A corner is *clear* if it has no errors.
A pair in error refers to a direction, with its one
erroneous designation.

Take any two extra bits $F$. Suppose these and the
designations are opposite at opposite cube corners.
Then there are a clear $r$ and distinct directions $i,j$
with
$$
 \begin{array}{c|c|c}
        \text{corner}&\text{pairs in error}&F\\ \hline
        r&\varnothing& a\\
        r^i&\{i\}&\bar a\\
        r^j&\{j\}\ \text{or}\ \{i\}&\bar a\ \text{or}\ a\\
        r^{ij}&\varnothing&\bar a
 \end{array}                                                       \tag{1}
$$
where $\bar a$ complements both bits of $a$. At $r^j$
the two choices in the display are paired in order. If
both intermediate errors occur at $i$, they have distinct
designation names.
The assertion uses the full Johnson edge bound, including
adjacency between two parallel choices of a common neighbor.
In particular if (1) never occurs then there is at most one
extra, even allowing changes of two extras on bad steps.

Throughout, a step is bad if a moving change is missing and
good otherwise. On a bad step one moving error toggles and
every other error stays fixed. On a good step both ends are
clear in the moving pair, and among the errors and $F$
together at most one bit changes. A step from a clear
corner therefore reaches a corner with at most one error.
Refer to the common Johnson neighbor argument above as the
diagonal test: both full diagonals of any matching square
cannot have Hamming distance $4s+2$.

## A middle corner and a three-direction constraint

Suppose $r$ and $r^{ij}$ are clear with complementary $F$,
and $r^i$ has an error at $i$. The latter corner has
$F(r^i)=F(r^{ij})$ by the good step in $j$. If $r^j$ is
clear its pattern is one of the two Hamming midpoints
between the complementary readings. Otherwise its error
has to be at $i$ or $j$, since an error elsewhere forces
both incident steps good with no extra changes. An error
at $j$ yields the first choice of (1). An error at $i$
forces $F(r^j)=F(r)$, giving the second choice. If these
two errors at $i$ have the same name, the full diagonal
from $r^i$ to $r^j$ has at least $4s+2$ changes, just
as the other diagonal does, violating the diagonal test.
This proves all claims about this square.

We need the following constraint on two **different**
midpoints. Write $0,c,d,cd$ for the four patterns using
a chosen basepoint and toggling the indicated bits.
Suppose $r$ is clear with $F=0$, and $r^i$ has an error
at $i$ with $F=cd$. Suppose that
$$
 \begin{array}{c|cccc}
       &r^j&r^k&r^{ij}&r^{ik}\\ \hline
       F&c&d&cd&cd
 \end{array}
$$
and all four listed corners are clear. Then
$$
    r^{jk}\text{ is clear with }F=0,\qquad
    r^{ijk}\text{ has an error at }i\text{ with }F=cd .        \tag{2}
$$

Put $q=r^{jk}$ and $z=r^{ijk}$. If $q$ is clear, its
pattern must be $0$ by the diagonal test on the square
through $r$. From its two clear neighbors $r^{ij},r^{ik}$
the pattern of $z$ is within one of $cd$ if clear and
equals $cd$ if not clear, since at least one of those
steps must be good. If clear, the step $qz$ would force
$F(z)=c$ or $d$. The square through $q,z$ and the neighbor
of $q$ with the other singleton then alternates, impossible.
Thus $qz$ changes two extras, proving (2) when $q$ is clear.

If $q$ has an error, it cannot be off $j,k$ since then
$F(q)$ would equal both $c$ and $d$. By symmetry take
the error at $j$, so $F(q)=c$. If $z$ also has an
error, it must be the same one, since a step in $i$
cannot replace the error of $q$ by a different error.
Thus $F(z)=cd$ as before. But now on the square
$r^j,r^{ij},z,q$ a hidden error at $j$ alternates with
an extra change, impossible by the diagonal test.
Consequently $z$ is clear, with $F(z)=c$.

### The two parallel common neighbors

In this last case use common Johnson neighbors $H_0,H_1$
on the two squares in $j,k$, fixing $i$ at its state at
$r$ and $r^i$ respectively. For both choose the same
empty pair and full pair, so $H_0,H_1$ are adjacent.
The diagonal from $r^j$ to $r^k$ is full, and so is the
diagonal from $r^i$ to $z$. Thus on each such diagonal
its common neighbor is at distance exactly $2s+1$ from
both ends and must preserve every bit common to the ends.

Read the $j,k$ designation lists relative to their values
at $r$, with counts of reversed bits $J,K$ at $H_1$.
The $i$ list at $H_1$ agrees with its clear state on
the $r^i$ side apart from possibly the one exceptional
bit; let $u$ indicate this exception. The extra pattern
is $c$ with an optional $d$, indicated by $v$. Comparing
to $r^i$ and then to $r^{ij},r^{ik}$ gives
$$
      J+K=2s-1+u+v,\qquad |J-K|\le v-u .
$$
Thus $u=v$ is impossible by parity, so
$u=0,\ v=1,\ J=K=s$.

The $i$ list at $H_0$ must equal the clear state on
the $r$ side. This uses $2s$ of the distance to $H_1$.
With at most one remaining change from $H_1$, an extra
pattern $c$ or $d$ at $H_0$ would leave the two counts
equal to $s$, too far from the opposite singleton at
$r^k$ or $r^j$. Keeping $cd$ requires decreasing one of
the two counts to be close enough to $r$. But unequal
counts then cost too much against one of $r^j,r^k$,
since each already costs one extra change. This proves
(2).

## Paths on a corrected edge

Assume (1) is absent. Let $E(x)$ be the set of pairs
in error, $P(x)=x^{E(x)}$ and $Z(x)=F(P(x))$. Again
[corrections in any order](Correct-All.md#the-correction)
give a clear point. For a cube edge read a path in the
square on the four extra patterns, from one corrected
reading to the other. Use a stay when equal, a single
step when adjacent. We specify the path when complementary.

A bad edge already collapses under $P$. On a good edge
correct every error common to its two ends. The step remains
good, since its own direction had no errors, so at most
one end has an error left. If the corrected readings are
complementary, that error is necessary. Thus one end after
the common shift is clear, and the other has error in some
pair $k$ off the step. The latter reaches its clear point
by one more flip in $k$. The clear points are therefore
at cube distance two. One intermediate has the error at
$k$ just described, so the **other intermediate is clear**
by the absence of (1). Use the path through its extra
pattern, a Hamming midpoint. In particular this path rule
depends only on the two clear points. It respects reversal
and simultaneous complementation.

## Every square has zero reduced walk

Two or more bad sides suffice immediately: each identifies
its ends under $P$, so there are at most two remaining
steps between the same clear points. Otherwise, apart from
a case settled directly below, take opposite corners $x,z$
with $E(x)=E(z)=A$.

To justify this choice, if there is one bad step in
direction $i$, its end with an error at $i$ loses that
error on the neighboring good step as well. Indeed the
opposite $i$-edge is good. These two removals both leave
the same errors, giving the required opposite corners.
If every step is good, the raw list of error bits and
extras traces stays and immediate reversals by the
[diagonal argument](Correct-All.md#shifting-a-whole-square-by-one-common-set).
The exception to a repeated raw value on opposite corners
is the cyclic word $u,u,v,v$ with adjacent raw values.
If all error sets are the same, the common shift gives
a clear square. If they differ, shift by their intersection.
One side becomes clear and both ends on the other have
one remaining error, off the two directions of the square.
The two transverse steps spend their extra slot on that
error. By the diagonal test the extras must be constant
over the shifted square, since a change on the clear side
would alternate with a hidden change. Thus the two
opposite corners with the same **error set** need not exist
here. Instead, on the side with the remaining error the
two further corrections use the same direction $k$.

Write $0$ for that constant pattern. The two final readings
on the corrected side are equal or adjacent. If neither
is $cd$, or both are $cd$, the paths cancel: in the latter
case the two midpoints are adjacent or equal since their
clear corners are neighbors (the clear side flipped in
$k$), so are equal. In the remaining case take the final
readings to be $cd,c$. The path to $cd$ must go via $c$.
Indeed if it used $d$, the square obtained by the further
common shift in $k$ would have three successive **clear**
corners with readings $d,cd,c$. The fourth comes by
flipping $k$ from a clear $0$ on the original clear side.
If clear, its reading must be $0$, violating the diagonal
test. An error off the square directions forces both
neighbors' readings equal, and one on a square direction
forces reading $0$ by the good step in $k$ and at the
same time the reading of one neighbor. Both are impossible.
This finishes the exceptional word.

### When the opposite readings differ

Return to $x,z$ as above, with $A$ disjoint from the
directions of the square. Shift the whole square by $A$.
The two opposite points $X=P(x)$ and $Z_*=P(z)$ are
clear. For an intermediate original corner $y$ put
$Y=y^A$. Its original error set equals $A$, adds one
pair to $A$ or omits one pair of $A$, except that an
error may also be removed on the bad step. These same
three options cover that removal too.

* In the equal case $Y=P(y)$.
* In the addition case $Y$ has just that one error.
  It may lie on a square direction when there is a bad
  side.
* In the omission case, say $E(y)=A\setminus\{l\}$,
  $Y=P(y)^l$, so is clear or has one error. If the error
  is off $l$ then this was a good hidden change and
  $F(Y)=Z(y)$.

Suppose first that $Z(x)\ne Z(z)$. If $Y$ is clear then
$F(Y)$ is within one of both readings, and within one of
$Z(y)$ as well. The path via $Z(y)$ reduces to the path
via $F(Y)$. In detail if $Z(y)\ne F(Y)$ we are in the
omission case. For either incident long step $Y$ is its
clear midpoint, since the other intermediate is the
neighbor of $X$ or $Z_*$ obtained by restoring the error
at $l$. Inserting $F(Y)$ on both steps therefore just
inserts a reversal or a stay, using the absence of
triangles in the Hamming square.

An error at $Y$ off the square directions forces equality
of the opposite readings and is excluded here. If the
error is on a square direction, the good step to one
neighbor gives $F(Y)$ equal to its reading. In the
omission case $Z(y)=F(Y)$ too, and the step to the
other neighbor cannot be long. Indeed that would require
$Y$ to be clear by the midpoint rule, the other
intermediate having the restored error at $l$.

In the addition case with error on a square direction,
correcting it takes $Y$ to one of $X,Z_*$ itself. The
step to the other neighbor would be long precisely when
$Z(x),Z(z)$ are complementary. If so, the other shifted
intermediate is clear by absence of (1) and is exactly
the midpoint prescribed for this long step.

Thus for adjacent opposite readings both two-step walks
reduce to the single edge joining them. For complementary
opposite readings either there is the prescribed long
step through the other clear intermediate, or the shifted
square is clear and the two midpoint readings agree by
the diagonal test. In all cases the two paths coincide
after reduction.

### When the opposite readings agree

Write $Z(x)=Z(z)=0$. A path by an intermediate reading
always cancels unless that reading is $cd$ and its two
paths from $0$ use different midpoints. For this to occur
at $y$, we must be in the addition case with error off
the square directions. Indeed a clear $Y$ is the same
midpoint on both sides if the steps are long, and in
the omission case a nonclear $Y$ cannot give a long step
since the other intermediate already has the error at
$l$. In an addition on a square direction, correction
takes $Y$ to one of the two clear neighbors.

Write $k$ for the added pair, so $Y^k=P(y)$ is clear
with reading $cd$ and $Y$ has error at $k$ and reading
$0$. The two clear midpoints $X^k,Z_*^k$ read $c,d$ in
some order. Apply (2) with root $Y^k$ and the base pattern
now $cd$. At the fourth shifted corner $W=w^A$ we find
an error at $k$, reading $0$, with $W^k$ clear and reading
$cd$. If $w$ also added $k$, its two paths use precisely
the same intermediates and the entire walk cancels.

The only remaining possibility is $E(w)=A\setminus\{l\}$,
where $l\ne k$ since $k\notin A$. Then $W^l=P(w)$ is
clear with reading $0$ (the step in $l$ introduces the
hidden error at $k$). The intermediate $W^{kl}$ between
$W^k$ and $W^l$ must be clear by absence of (1).
Its reading differs from one of the two midpoints $c,d$,
say from the one at $X^k$. Use (2) again with root $W^k$,
error neighbor $W$, and clear arms through $W^{kl},X^k$
to $W^l,X$. It forces $X^l$ to have error at $k$. But
$X^l$ has error at $l$, since this point corrects all the
original errors of $x$ except the one at $l$. This is
impossible, finishing the square proof.

## The contradiction

Lift the paths to the tree of reduced walks, as in
[the one-change argument](Correct-All.md#ending-on-a-tree).
Cancellation on each square makes the lift independent
of the input path. Include the intermediate vertices of
all lifted steps in the finite image subtree. Complementing
inputs and extra patterns induces an isometric involution
there too: the distance between any two lifted vertices,
including intermediates, is the reduced length along any
joining walk with the appropriate partial steps included.
The path rule respects complementation, so these lengths
are preserved. The center of the tree gives an extra
pattern at distance at most one from its complement,
a contradiction.
