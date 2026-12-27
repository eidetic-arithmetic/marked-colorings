# Bipartite choices for two errors at the same pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The two-intermediate bound](Opposite-Intermediates.md) · [Correcting all pairs](Correct-All.md)

## A dichotomy for each pair of extras

Use the matching hypotheses 1 and 2 of
[the correction theorem](Correct-All.md#an-exact-bound-on-one-matching)
and fix two extra bits $F$, as in
[the opposite-intermediate theorem](Opposite-Intermediates.md#a-necessary-square-on-every-matching-with-two-extras).
Use its terminology. On the $2s$ designation names of each
direction $i$ draw a graph. Join two names if they are the two
distinct errors in the second alternative of (1) there, with
both errors at $i$.

Then at least one of the following must hold.

* There is a clear $r$ with $r^{ij}$ clear and $F(r^{ij})$
  complementary to $F(r)$, where $r^i$ and $r^j$ have
  errors at $i$ and $j$ respectively and both read $F(r^{ij})$.
* At some direction the name graph contains an odd cycle.

In particular for $s=1$ the first alternative is necessary.
No restriction on the number of changes of extras on bad steps
is used.

Assume neither holds, and choose a proper two-coloring on
each name graph. We extend the reduced-path proof in
[the two-intermediate bound](Opposite-Intermediates.md#paths-on-a-corrected-edge).
Here are the extra local facts and the details of how the
path choices change.

## Choosing a midpoint

For two clear corners $r,r^{ij}$ with complementary readings,
if at least one intermediate is clear, use its reading as
midpoint. When both are clear the two readings coincide by
the diagonal test. When both are erroneous, the
[intermediate calculation](Opposite-Intermediates.md#a-middle-corner-and-a-three-direction-constraint)
applies after a possible reversal of the diagonal: either
intermediate must have its error on one of $i,j$, so choose
as root the end that reaches it by flipping its erroneous
direction. By assumption the two errors must occur on the
same direction, on names of opposite colors. The two
erroneous corners read complementary $F$-patterns. Use as
midpoint the pattern on the corner with error of color zero,
with its **first** extra bit flipped. This is unchanged by
reversing the clear diagonal, and complements when the
whole input is complemented.

In particular this prescribes a path for every long step
of the corrected readings $Z(x)=F(P(x))$,
$P(x)=x^{E(x)}$. As in the original proof the clear ends
then have cube distance two, and at least one intermediate
is erroneous. Use stays and single edges as before.

## Two different chosen midpoints

Write $0,c,d,cd$ relative to an arbitrary base pattern.
Suppose $r$ is clear with reading $0$ and $r^i$ has error
at $i$ with reading $cd$. For two distinct directions
$j,k$ off $i$ suppose $r^{ij},r^{ik}$ are clear with
reading $cd$. If the chosen midpoints to these two ends
are different, then
$$
   r^{jk}\text{ is clear with reading }0,\qquad
   r^{ijk}\text{ has error at }i\text{ with reading }cd.       \tag{1}
$$
Moreover the midpoints from $r^{jk}$ to $r^{ij}$ and
$r^{ik}$ are respectively the same as those from $r$.

If $r^j,r^k$ are both clear this is exactly
[the three-direction constraint](Opposite-Intermediates.md#a-middle-corner-and-a-three-direction-constraint).
If both have errors they must be at $i$. Both names have
color opposite to the name of the error at $r^i$, and
both corners read $0$. The chosen midpoints coincide.

In the remaining case suppose $r^j$ has error at $i$ and
reading $0$, while $r^k$ is clear with reading $c$.
Write $q=r^{jk}$ and $z=r^{ijk}$. Any error at $q$ must
be identical to the one at $r^j$, since $q$ is one step
from the clear $r^k$ and the $k$-step from $r^j$ cannot
replace an error off $k$ by another one. In that case
$q$ reads $c$, and the square through $r,r^j,r^k,q$
alternates a hidden error with an extra bit, impossible.
Thus $q$ is clear with reading $0$.

If $z$ has an error, one of its two steps to the clear
$r^{ij},r^{ik}$ is good and uses a hidden error, so
$z$ reads $cd$. Its step to $q$ therefore requires the
error on $i$. If $z$ is clear it reads $c$ or $d$ since
it is adjacent to both $0$ and $cd$ on clear steps. This
last case is impossible by parallel common neighbors,
as follows.

Use the two squares in $j,k$ with $i$ fixed on either side.
For the square through $r$ the diagonal $r^j,r^k$ has
distance $4s+2$; for the other square $r^i,z$ does.
Each square has three corners with the same extra pattern
and one corner differing in one bit. Among the three
corners with the same reading, one has an error on the
fixed direction, opposite the exceptional reading.
The [parallel-neighbor calculation](Opposite-Intermediates.md#the-two-parallel-common-neighbors)
on the side with exactly this configuration gives that a
common neighbor has the repeated extra reading and the
clear state of the fixed list. For explicitness let $J,K$
count reversals on the varying lists relative to the
erroneous corner, let $u$ indicate the error on the fixed
list and $v$ agreement with the repeated reading. The full
diagonal fixes all its common labels. Comparing to the
erroneous end and its two neighbors gives
$J+K=2s-1+u+v$ and $|J-K|\le v-u$, forcing $u=0,v=1$.
But the two common neighbors using the same empty and full
pairs are adjacent, and already differ on all $2s$ fixed
designations and both extras.

This proves (1). For the conclusion about midpoints, a clear
intermediate is shared by the paths from the two roots to
the corresponding end. An erroneous intermediate $r^j$
has the same name at either use and it must be opposite
in color to both errors at $r^i$ and $z$. Thus the choice
agrees in that case too.

## Reduction of the walks

We spell out the changes to
[the square proof](Opposite-Intermediates.md#every-square-has-zero-reduced-walk).
The case of two or more bad sides is unchanged since
paths depend only on the clear endpoints. Otherwise the
same reduction gives opposite $x,z$ with $E(x)=E(z)=A$
off the square directions, **with identical erroneous
names**. Indeed the repeated raw value gives this in
the all-good case, and the two removals of the same
error give it in the one-bad case.

There is again the exception of two adjacent copies of
each of two raw values. The argument there reduces it to
a square with a clear side, errors at a common direction
$k$ on both remaining corners, and all four readings
$0$. The two erroneous names agree since steps along
their side are good. Flip the entire square in $k$. The
formerly erroneous side becomes clear. If neither of its
new readings is $cd$, the original corrected walk cancels.
Suppose one is $cd$.

If the intermediate obtained by flipping the corresponding
clear corner in $k$ is clear too, it is a midpoint, and
the argument there applies: if the other new reading is
$cd$ and its intermediate is clear the two midpoints
coincide. If that intermediate is erroneous it must have
an error at $k$ with reading $cd$, impossible on the good
step to the first midpoint. If the other reading is a
singleton, a different first midpoint is excluded by the
same three-clear-corner diagonal test.

If instead this intermediate has an error, it must be
at $k$ with reading $cd$. The fourth shifted corner is
one step from a clear $0$ by flipping $k$. If clear,
it would read $cd$ by the step to the erroneous
intermediate, impossible on a clear step from $0$.
Thus it has the same error as the intermediate, since a
transverse step cannot replace the error. The shifted
square now has two parallel steps changing a hidden error
at $k$, so the two new readings must agree by the diagonal
test. Both are $cd$ and the two midpoint choices use
identical colors and patterns. This proves cancellation
in the exception as well.

### Distinct opposite readings

Shift by $A$ and use $X=P(x), Z_*=P(z)$ as before,
with $Y=y^A$ for an intermediate original corner $y$.
All arguments for clear $Y$ are unchanged since a clear
midpoint is still used. An error at $Y$ off the square
directions forces equality of the opposite readings.

If the error is on a square direction and $E(y)$ omitted
$l$ from $A$, then $Y=P(y)^l$ and $F(Y)=Z(y)$ as before.
A long step to a neighbor would give two erroneous
intermediates on **different directions**, one this
square direction and one the restored error at $l$.
This is excluded. If $E(y)$ added the square direction
to $A$, correcting it takes $Y$ to one of the clear ends
$X,Z_*$, so any long step uses precisely the midpoint
prescribed between these two ends.

These rules prove equality of the reduced paths between
$X,Z_*$: when their readings are complementary and the
two intermediates both erroneous, either one uses the
same prescribed midpoint between them. The cases with
a clear intermediate or adjacent opposite readings are
exactly as in [the original reduction](Opposite-Intermediates.md#when-the-opposite-readings-differ).

### Equal opposite readings

Suppose both opposite readings are $0$. A path by an
intermediate reading cancels unless it goes via $cd$ and
the two midpoints differ. When $Y$ is clear both long
steps still use $Y$. If $E(y)$ omitted $l$ and $Y$ has
an error, long steps require this error at $l$ since
$Y=P(y)^l$. Then the other two intervening points
$X^l,Z_*^l$ have the same restored error name at $l$.
They are being paired with the same error at $Y$, so
both paths use the same midpoint.

Consequently differing midpoints require that $E(y)$
added a pair $k$ off the square directions. Apply (1)
as in [the equal-reading argument](Opposite-Intermediates.md#when-the-opposite-readings-agree)
with root $P(y)=Y^k$, error neighbor $Y$ and ends
$X,Z_*$. At the other shifted corner $W=w^A$ we obtain
an error at $k$, with $W^k$ clear reading $cd$.
The midpoints from $W^k$ to $X,Z_*$ agree with those
from $Y^k$. Thus the paths cancel if $E(w)$ added $k$.

Otherwise $E(w)$ omitted $l\in A$, with $l\ne k$ and
$W^l=P(w)$ clear reading $0$ as before. Choose between
$X$ and $Z_*$ an end whose midpoint from $W^k$ differs
from the one to $W^l$, say $X$. Apply (1) at root
$W^k$ with error neighbor $W$ and ends $W^l,X$.
It forces an error at $k$ on $X^l$, where instead the
restored error is at $l$. This finishes the reduction.

Finally these paths still commute with reversal and
complementation. The [tree center contradiction](Opposite-Intermediates.md#the-contradiction)
proves the dichotomy.
