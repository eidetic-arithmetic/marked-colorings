# All shortest three-unit intervals have full lists at equality

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Internal steps at the short column](Short-Column-Interior.md) ·
[Only one shortage](One-Short-Column.md)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
take a complementary monotone extension minimizing
the sum of Hamming distances over the exchanges.
If $q+r=n$, **every shortest three-unit interval
has all common lists full**.

Use $n\ge15$ by the [price through fourteen](Fourteen-Signs.md#the-theorem)
and the earlier prices. Suppose a list is short.
Orient the interval $xK,xV$ with offsets one at
$xK,-xK$, and keep the notation and conclusions of
[the internal calculation](Short-Column-Interior.md#result).
There is only one short column $v$, all rows being
full. Write $T=K-u+v$. Let $P$ denote the palette.
The two exceptional indices $i\in x$, $j\in -x$
exist by that calculation, with
$$
                 W_i=A+\xi,\qquad W_j=B+\eta,
                 \qquad |A|=|B|=s-1 .
$$
They are the only exceptions. In particular $A,B$
lie in $U$, the $2sq$ names distinguishing
$xK,-xK$. Let $C$ be the $sr+2$ names present
at both. The disjoint common losses $D_u$ cover
$C\setminus\{\alpha,\beta\}$.

## Full steps into the exceptional indices

Take any ordinary $l\in -x$ and put $y=x-i+l$.
The transfer of $\xi$ and restoration of both
loss extras give
$$
\begin{aligned}
 P(yT)&=P(xK)-A+W_l-D_u+B_v,\\
 P(-yT)&=P(-xK)-W_l+A-D_u+B_v+\xi+\eta .
\end{aligned}                                                     \tag{1}
$$
In particular $E(yT,-xK)=0$. Their distance is
$q$ and they differ on $U\setminus(A\sqcup W_l)$
and on $D_u\sqcup B_v$. Hence all steps from
$-xK$ towards $(yT)^c$ are full. They include
$-xK\to -yK$, removing $l$ and adding $i$,
since $l$ is in both $yT,-xK$ and $i$ outside
both. This step therefore loses $W_l+\beta$
by the already known complete loss list.

It follows, also in the other order, that
**every internal step with ordinary departure**
is full and loses the corresponding repeated
extra, even on an exceptional arrival. On each
side $q(q-1)+r^2>n^2/2$ steps lose the extra as
in the [numerical bound](Short-Column-Interior.md#a-transfer-in-both-directions).
Thus no step removing $i$ from $xK$ can lose
$\alpha$. Otherwise it is optional and the
[complementary modification](Single-Restoration.md#minimizing-the-sum-of-distances)
improves the sum. Likewise all steps removing
$j$ from $-xK$ keep $\beta$.

## The exceptional departures are not full

We keep the same $y=x-i+l$. Write $F$ for the
changes from $xK$ to $yK$, $e$ for their excess.
By comparison with $-xK$ at distance $q-1$,
$$
                    2|F\setminus U|-e\le3 .                 \tag{2}
$$
Choose a row $u$ avoiding $F$ in $D_u$, since
at most two changes are outside $U$. By (1),
$E(xK,yT)=-2$ at distance two. Thus the path
through $yK$ repeats at most two changes.
Every loss on the first step outside $A$ must
repeat, since $D_u$ is avoided. Therefore the
losses from $xK$ are in $A$ plus at most two
names, neither of which is $\alpha$.

If the step were full, choose an ordinary
$h\in x$ avoiding those two names in $W_h$.
That step and the one removing $h$ instead
with the same arrival $l$ would have identical
gains, but disjoint losses of size $s+1$ since
the latter loses $W_h+\alpha$. Their targets
are adjacent, a contradiction.

In particular $e\le0$, so at most one change
is outside $U$ by (2).

## Which common name is lost?

Put $z=z(yK)$ and $f=E(yK,-yK)$. Since $-yK$
has offset zero, $f\le3$. Indeed $f=4$ is
impossible as it would produce a four-unit
interval restoring zero at the neighboring
$xK,-xK$, forcing full lists there by
[alternating shortages](Alternating-Shortages.md#result).
Larger excess is excluded by minimality of $q$
and the step bound.

If the step from $xK$ loses a member of $C$,
it must be $\beta$. Indeed it cannot be
$\alpha$. Any other such loss $c$ would lie
in some $D_u$. Then both $c,\beta$ distinguish
$yK,-yK$, since $-yK$ loses just $\beta$ on
$C$ and the first step has at most one change
outside $U$. Yet the step $-yK\to-yT$ changes
both in this row by (1). This violates the
[first remaining-distance comparison](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor),
since $3-f-1+4\ge3$.

Suppose now $yK$ keeps all of $C$. Then it
shares at least $sr+1$ names with $-yK$, giving
$f\le z$. The latter step to $-yT$ restores
$\beta$, a distinguishing name, forcing $f\ge2$
by the same comparison. But $z\le2$. Indeed the
step to $yK$ on arrival $l$ has available gains
in $W_l+\xi$ by the [ordinary cell result](Short-Column-Interior.md#result).
Therefore all $s-1$ names of $B_v$ must be
gained from $yK$ on going to $yT$, giving
$s-1\le s+1-z$.

Thus $f=z=2$, and the intersection of the two
old palettes is exactly $C-\beta$. In particular
$yK$ lacks $\xi$. Otherwise $-yK$ lacks it by
this intersection, and $-yK\to-yT$ would
restore both $\xi$ and $\beta$ as distinguishing
names. Consequently $yK$ gains all of $W_l$ from
$xK$, since $yT$ contains this list and the
entire gain capacity from $yK$ to $yT$ is used
by $B_v$.

There can be at most one ordinary $l$ for which
$yK$ keeps $C$. Indeed two such $l$ would give
adjacent targets at offset two, one with its
whole list $W_l$ gained and the other lacking it
by the available gains on that other arrival.
This requires $s$ gains from offset two, impossible.

## The cross comparison

Choose an ordinary $l\in -x$ so the step removing
$i$ and adding $l$ at $xK$ loses $\beta$. Reversing
sides, choose an ordinary $h\in x$ so the step
removing $j$ and adding $h$ at $-xK$ loses
$\alpha$. Neither step is full, and these are
their only changes outside $U$. Thus at most
$2s-1$ changes on each step are in $U$.
The two targets still differ there on at least
$$
                      2sq-2(2s-1)=2s(q-2)+2
$$
names. They also differ on $\alpha,\beta$.
But they are at distance $q-2$, since both now
contain $K$ and $h,l$, with no further common
points. The excess of at least four contradicts
minimality of $q$.
