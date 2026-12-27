# Keeping a full step fixed along two exterior intervals

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Two thresholds](Opposite-Slices.md#two-distances) ·
[Alternating shortages](Alternating-Shortages.md#two-blocks)

## A simultaneous extension obstruction

Use the actual marked setting after equalization. Let $r$
be the first distance of excess at least three. Suppose
$X_0,X_1$ differ by one exchange, and consider a path of
$t$ further exchanges on points outside that exchange.
Make them simultaneously at $X_0,X_1$, ending at $Y_0,Y_1$,
so both paths have length and distance $t$.
Suppose
$$
                   t\le r,\qquad E(X_i,Y_i)\ge2\quad(i=0,1).
$$
Then **a full step $X_0X_1$ cannot have all its changing
names constant between the respective endpoints**
$X_i,Y_i$ of both paths.

Indeed suppose it does. On either path, the excess of the
remaining segment after one step is at most two. The first
step has excess at most one, so it changes only names
distinguishing the endpoints, since an additional change
would cost two on concatenation. The full set of $2s+1$
names between $X_0,X_1$ is therefore still present as
differences after the steps. The new vertices are adjacent,
so on all other names their changes are identical. But a
full step interchanges offsets $z,1-z$ by the [loss and
gain capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
Thus on the two paths each first step has at most
$$
                    s+\min(z,1-z)\le s
$$
losses and as many allowed gains. Both remaining segments
still have excess at least two. The same argument repeats
to the end, impossible at distance zero.

## The exchange test when the thresholds add to the dimension

Suppose $q+r=n$, and take the [two blocks](Alternating-Shortages.md#two-blocks)
of sizes $2q,2r$. At any $C$ use $-C$ for complementation
within the first block, keeping the second choice $K$ fixed.
Write $V$ for its complement in that block. Record a state
at $C$ relative to any disjoint $s$-lists on each internal
point, with fixed values on all other names. The state is
the set of all names disagreeing with this reference, with
no signs needed.

Suppose two neighboring positions $x,y$ reverse their
two states, in the sense that
$$
           \text{state}(x)=\text{state}(-y),\qquad
           \text{state}(y)=\text{state}(-x).
$$
Then
$$
             E(xK,yK)=E(xK,-xK)=E(yK,-yK)=0 .
$$
In particular a reversal is impossible for distinct clean
ordinary readings relative to the same natural lists, even
though the opposite cross comparison is at length $r+1$
after complementation.

For the proof let $N$ be the union of the two lists moved
by $xy$, and $U$ the union of all internal lists. Write $H$
for the symmetric difference of the two states. The changes
on $xy$ are $N\triangle H$, and the two opposite change sets
at $x,-x$ and $y,-y$ are both $U\triangle H$. Hence
$$
  0\le E(xK,-xK)=E(yK,-yK)
                =E(xK,yK)-2|H\cap(U\setminus N)|\le1 ,
$$
using the bound three on excess at distance $r$ and the
step bound. Thus $N\triangle H$ is contained in
$U\triangle H$. All its names stay fixed between the
respective endpoints of the exterior paths
$xK\to xV$, $yK\to yV$ by complementation. Both paths
have excess at least two, ruling out a full step.

## A two-step obstruction for exterior changes

Here is a companion test for two exact opposite matches.
Suppose $x,y$ are at distance two in the first block. At
$xK,-xK,yK,-yK$ suppose all internal lists correct and
all other names read identically. For each exterior
neighbor $T$ of $K$, write $S_x,S_{-x},S_y,S_{-y}$ for
the respective changes on replacing $K$ by $T$.
These steps are full since the exterior intervals have
excess three at distance $r$. They avoid all the
internal lists.

It is impossible that at **two adjacent** such choices
$T$ the two arrays are reversed,
$$
                      S_x=S_{-y},\qquad S_y=S_{-x}.
$$
In fact, $S_x,S_{-x}$ differ on at least two names by
[the array formula](Signed-Intervals.md#an-additive-array-of-exterior-distances).
Under reversal they differ on exactly two, since
$xT,yT$ differ on $4s$ internal names and have excess at
most two. Every first step between them is full and
changes only distinguishing names. The same applies to
$-xT,-yT$.

Take any internal intermediate $w$ between $x,y$ and
write $A,B$ for the changes from $xT,-xT$ to $wT,-wT$
respectively. Both lie in the set distinguishing $xT$
from $-xT$, namely all internal names and the two
additional differences. Since $xT,-xT$ have equal
offsets, their full steps have equal numbers of losses
and equal numbers of gains. These two counts differ
by an odd number. Hence $A\ne B$, since on the same
set the two steps would interchange losses and gains.
It follows that
$$
                 0\le E(wT,-wT)=2-|A\triangle B|\le0 .
$$
This cannot hold for the same $w$ at two neighboring
choices $T$ by [the two-block equations](Alternating-Shortages.md#two-blocks).
