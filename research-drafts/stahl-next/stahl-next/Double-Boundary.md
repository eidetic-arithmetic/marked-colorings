# A four-unit interval cannot be the middle obstruction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Opposite slices](Opposite-Slices.md) · [The three-unit bound](Odd-First.md)

## The first gap at the next boundary

In the [actual marked setting](Opposite-Slices.md#two-distances)
let $r$ be the least distance with excess at least three
and $q$ the least with excess at least four. If
$$
                             n=2r+2,
$$
then **$q\ge2r-1=n-3$**. In particular the excess is
nonnegative at every distance at least four.

Indeed [the threshold inequality](Opposite-Slices.md#two-distances)
leaves only $q=r+1$ to exclude. Suppose this holds, so
$n=2q$. We have $q\ge7$, using the marked prices at
[rank nine](Nine-Routes.md#theorem) and
[rank eleven](Twelve-Signs.md) and the earlier ranks.
As usual write $s$ for the equalized weight.

## Four exceptional names on the first block

Take $X=IK,Y=JK$ at distance $q$ with excess four. All
four blocks $I,J,K,V$ have size $q$, with $V$ the unused
points. We first repeat the central comparisons in
[the opposite-slice argument](Opposite-Slices.md#endpoint-lists-at-four-units),
explaining why they still work when the exterior distance
is $q$ instead of at most $r$.

Every first and last step is full. The endpoint changes
are disjoint off their common row and column since the
distance there is $q-2$. At the same cell, complementing
the vertex on the last-step side gives excess
$1+2u_i+2v_j$ at distance $q$. This odd number is at most
three since the maximum excess there is four. Thus
$u_i+v_j\le1$ and the two endpoint offsets may be taken
to be zero after simultaneous complementation.

Take the connected set of choices $C$ of $q$ points
from $I\cup J$ with $2\le p=|C\cap J|\le q-2$, closed
under complementation $C\mapsto\bar C$ in that block.
The [opposite middle comparisons](Opposite-Slices.md#two-opposite-middle-choices)
apply since $p,q-p<r$. Their intersection count $b$ again
satisfies $2b-1\le3$ by the odd bound at distance $q$.
Thus $b\le2$. The [separate count of losses and gains](Opposite-Slices.md#equal-losses-and-gains)
gives $b=2$ and $z(CK)=0$, and
[recovery of the lists](Opposite-Slices.md#recovery-of-every-point-list)
applies unchanged.

In particular the palettes at $CK$ have the natural
$s$-lists on $I\cup J$ and fixed readings outside them.
The $2sq+4$ names separating $X,Y$ consist of those lists
and four others. Off the lists the readings at $CK$ differ
from $X$ by one loss and one gain, and from $Y$ by one
loss and one gain. These two pairs are disjoint. Equivalently
write the differences from $CK$ to $X,Y$ off the lists as
$$
              \text{lose }L_X,\ \text{gain }M_X,\qquad
              \text{lose }L_Y,\ \text{gain }M_Y .
$$
The four names do not depend on $C$.

## The exterior arrays

At each $C$ the vertices $CK,CV$ agree on the internal lists
and differ on **every other name**, by complementing $\bar C K$.
Their excess is three at distance $q$. At $CK$ let $S_{ij}(C)$
be the changes on removing $i\in K$ and adding $j\in V$.
At $CV$ take the reverse step with changes $T_{ij}(C)$.
Thus $T_{ij}(C)=S_{ij}(\bar C)$.

Every such step has excess zero or one and leaves the internal
lists unchanged. Indeed the remaining distance is $q-1=r$,
of excess at most three, so even one change outside the
endpoint differences is impossible. Call the two possibilities
short and full. A short step leaves a shortest three-unit
interval. Its new endpoint has offset zero when starting
at $CK$: its offset is central by
[the full-list comparison](Signed-Intervals.md#one-full-list-centers-both-endpoints),
since $n-r=r+2\le2r-2$, and even by parity.

Thus every first step from $CK$ loses exactly $s$ names.
This exhausts the loss capacity, so the loss list $D_i(C)$
depends only on the departure. In fact it is independent of
$C$. For fixed $i,j$ compare the resulting vertices at
neighboring choices $C,C'$. The internal lists already use
$2s$ changes, leaving at most one. A difference between two
loss lists of size $s$ would require at least two changes
among the names present at both initial vertices. This proves
constancy by connectedness. Write $D_i$ for these lists,
also the gains at $CV$ in the reverse steps.

For $i\ne k,j\ne l$ the vertices after the first and reverse
steps are at distance $q-2=r-1$. Their excess is
$$
      3-[S_{ij}\text{ full}]-[T_{kl}\text{ full}]
                                  +2|S_{ij}\cap T_{kl}|\le2.
$$
Hence the changes are disjoint and at least one step is full.
In particular $D_i$ are pairwise disjoint. Call a row clean
if $D_i$ avoids $L_X,L_Y$. At least $q-2$ rows are clean.

## Two forced gains

Choose $C$ at rank three, so both $C,\bar C$ have ranks
between three and $q-3$. At either choice, **a full first
step in a clean row gains both $M_X,M_Y$**. Indeed the
distance to $X$ increases from $p$ to $p+1<r$. The previous
excess was two, forcing an overlap with the changes from
$CK$ to $X$. The internal lists have not moved and $L_X$
is avoided, so $M_X$ is gained. Repeat with $Y$.

For any two cells off each other's row and column in clean
rows, exactly one of the first and reverse steps is full.
They cannot both be full because their change sets would
share both names. In particular a short first step exists
in a clean row at $C$ or $\bar C$. Use that choice, still
called $C$, and write $W=C(K-i+j)$ for its endpoint.
Its changes avoid both $M_X,M_Y$ by disjointness from
a full reverse step in another clean row and another column.

## Repeat one step later

The interval $W,CV$ has length $r$ and excess three. Its
departure and arrival sets are $K-i,V-j$. All last steps
viewed from $CV$ are full. Their losses depend only on
the arriving point $l\in V-j$ of the forward interval.
Each of these loss lists contains both $M_X,M_Y$: take
any clean row other than $i$ and use the preceding comparison
at $\bar C$.

Use the [signed common lists](Signed-Intervals.md#an-additive-array-of-exterior-distances)
for this new interval. Each common list in a column has size
at most $s-1$. Indeed its last loss list has size $s+1$,
and neither of the two repeated names may occur in its
first gain list by disjointness from the other columns.
Since $n-r=r+2\le2r-2$, the sum of any row and column
shortages is at most one. Every common row list has size $s$.
Hence the first losses in row $k$ are exactly $D_k$,
the gains on the reverse step at $CV$.

Take a first step in this interval in a clean row $k$
to a vertex $Z$. Both steps from $CK$ together avoid
$L_X,L_Y,M_X,M_Y$ and the internal lists. Their changes
are disjoint since the second step uses only names still
differing from $CV$. Thus the excess from $CK$ to $Z$
is one. From the nearer of $X,Y$ to $CK$ the distance
is three and the excess two. There is no cancellation
on continuing to $Z$, giving excess three at distance
five. Yet $5<r$ since $q\ge7$. This contradiction proves
the claim.
