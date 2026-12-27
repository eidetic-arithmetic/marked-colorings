# A full edge that reverses must change throughout the exterior middle ranks

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction) ·
[Opposite orders](Five-Strict-Sum.md#opposite-orders) ·
[Ordering at equality](Five-Exterior-Order.md#ordering-a-tie)

## A general condition on a full edge

Use the [actual marked setting](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
after equalization, with first three-unit distance $r$.
Let $x,y$ differ by one exchange, and let $K,V$ be
disjoint $m$-sets outside $x\cup y$, where $|x|=|y|=n-m$.
Write $C$ for the names differing between $xK,yK$. Suppose

* $|C|=2s+1$, so this step is full,
* each of its changing names keeps its respective value
  at $xV,yV$, and
* $E(xK,xV)=E(yK,yV)=2$.

In particular these are the conditions of a reversal of
two consecutive clean readings in the
[opposite order argument](Five-Strict-Sum.md#opposite-orders).
We require no assumptions on other internal choices.
Take $r<m\le2r$.

For $T\in\binom{K\cup V}m$ put $k=|T\cap V|$. Call a
side $w=x,y$ active at $T$ if $wT$ differs from $wK$
on a name of $C$.

1. Throughout $m-r\le k\le r$ **at least one side is active**.
2. At $m-r<k<r$ each active side changes just one member
   of $C$, and has excess two to both ends. If both sides
   are active they change different members.
3. At $m=r+1$ **all $m^2$ first exterior steps at one
   of $xK,yK$ are full**. The same holds at the other
   end, possibly on a different side.

## The two freezing tests

Suppose neither side is active. The edge $xT,yT$ retains
the $2s+1$ differences, so on all other names the changes
from $K$ agree on the two sides. Likewise the edge $xV,yV$
itself has no further differences. All three edges have
the same directed losses and gains, so their offsets agree
at their respective starts, by fullness.

It follows that the two prefix excesses to $T$ are equal
and even, and likewise the two suffix excesses from $T$
to $V$. Their sum on either path is at least two. Thus
either the prefix or the suffix excesses are both at
least two. Both lengths $k,m-k$ are at most $r$ so this
contradicts [simultaneous freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction)
on the indicated part. This proves assertion 1.

For $w=x,y$ let $c_w(T)$ count all names which agree at
$wK,wV$ and differ at $wT$. We have
$$
            E(wK,wT)+E(wT,wV)=2+2c_w(T).                      \tag{1}
$$
At an interior rank both excesses are at most two.
Thus an active side has $c_w(T)=1$ and equality on both
segments. If both sides change the same member of $C$,
the edge $xT,yT$ is still full with the orientation of
exactly one difference reversed. The number of losses
from $xT$ differs by one from that at $xK$, so by
fullness their offsets have opposite parity. This
contradicts $E(xK,xT)=2$, proving assertion 2.

For assertion 3 take $k=2$, an interior rank since
$r\ge3$. For an active side every first step toward
$T$ must be full, since its prefix of length two has
excess two. If each side has a nonfull first step,
put both departures into the two points removed from
$K$ and both arrivals into the two points inserted,
adding arbitrary other points as needed. Neither side
can be active at this $T$, impossible.

## Consistency of the changed name

At $m=r+1$ the active side at a first step $T_1$
also changes just one agreeing name and that step is
full. This follows from (1) with the two excesses at
most one and three. Its remaining interval to $V$ is
a shortest three-unit interval, so
[only names distinguishing its endpoints can change](First-Excess.md#the-interval-has-no-other-changing-labels).
Consequently if a side is active at $T_1$ and again at
a later $T$ along any shortest path, it must change the
**same** name of $C$. The same assertion holds for a
first step viewed from $V$.

For instance if one side has any nonfull first step,
then all first steps on the other side that change a
name of $C$ change the same one. Pair the given cell
with any other in a two-step prefix as above. At the
second vertex only the other side can be active, and
its changed name is already required by the given cell.

## A direct switch between the two sides

Here is another restriction for general $r<m\le2r$.
Suppose consecutive choices $T,T'$ on an increasing
exterior path both have interior ranks. Suppose only
$x$ is active at $T$ and only $y$ at $T'$. Write
$c,d$ for their changed names in $C$. At each of the two inactive corners, **exactly one of
the two incident edges of the square is full, and the
other has excess zero**.

Indeed the change on $c$ at $xT$ must be undone on
the step. Thus $E(xK,xT')\le 2+1-2=1$. By (1)
and the upper bound two from $V$, this prefix excess
$a$ is zero or one. The complete formula with the number
of undone changes shows that exactly one change was
undone and $E(xT,xT')=a$. Also (1) gives $c_x(T')=0$.

At $T'$ exactly $2s$ differences in $C$ remain.
The outside changes from $K$ on the two sides have
sizes $2s(k+1)+a$ and $2s(k+1)+1$, since only $y$
changes a member of $C$ and its prefix excess is two.
The outside change sets therefore differ in exactly
$1-a$ names by parity and the bound $2s+1$ on the
edge. This proves the assertion at $xT'$. Reverse
the two sides and the path to prove it at $yT$.

If both exterior steps $xT\to xT'$ and $yT\to yT'$
are full, the two sides therefore agree outside $C$
at $T$ and again at $T'$. In this case $c,d$ have
the same direction on the original edge.
Write $d_0=|P(yK)|-|P(xK)|$, and let $\sigma_b=1$ for
a gain of $b$ on this edge and $-1$ for a loss. Then
the size differences at $T,T'$ are respectively
$d_0-\sigma_c,d_0-\sigma_d$. They are negatives of
one another since both steps toward $T'$ are full and
reverse offsets. Thus $2d_0=\sigma_c+\sigma_d$.
As $d_0$ is odd, both signs are equal, and the
original offsets must be zero and one in some order.
