# The first two excess thresholds add to less than the dimension

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Weak inequality](Six-Point-Support.md#result) ·
[Outer-rank realization](Five-Crossing-Columns.md#common-realization-on-the-outer-ranks) ·
[Freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction)

## The theorem

Suppose there is a saving at demand $1+e(C)$ on $KG(2n,n-1)$.
For a complementary monotone extension minimizing the sum of
palette distances over exchanges, let $r,q$ be the first
distances attaining excess at least three and four in the
[actual marked setting](Opposite-Slices.md#two-distances).
Then
$$
                              r+q<n .
$$
Equivalently a negative excess occurs at distance **strictly
larger than $r$**. For the proof we study the first interval
of excess five, recover common lists on two opposite ranks,
and use the same lists in two ways at every intermediate
vertex. The final contradiction is on a single path.

By [six-point support](Six-Point-Support.md#result) it
suffices to exclude $q+r=n$. Suppose equality. Write $t$
for the first five-unit distance, $m=n-t$ and $p=r-1$.
By [the threshold bound](Three-Times-Threshold.md#result),
[the first five units](First-Five-Units.md#result)
and [the last-distance theorem](Last-Five-Bound.md#theorem),
$$
           q\ge3r+1,\qquad q<t,\qquad 3\le m<r .
$$
Thus $p\ge3$, $t-p<q$, $2p<t$, $m+2p<q$.

Take a shortest five-unit interval $X=IK$, $Y=JK$ with
$X,Z=Y^c$ high after equalization to weight $s$ and choice
of orientation. Write $x=X-S+T$ for $S\subset I,T\subset J$
with $|S|=|T|=a$ and $-x$ for the opposite choice at $K$,
replacing $S,T$ by their respective complements.
All common loss rows are full by the
[loss row theorem](Five-One-Row.md#result). Hence by
[common realization](Five-Crossing-Columns.md#common-realization-on-the-outer-ranks)
we have disjoint $s$-lists $A_i,N_j$ for every point
$i\in I,j\in J$, five names $L,R,P,Q,W$ and the following
palettes, with $U$ the common names. Subscripts on lists
denote unions.
$$
\begin{array}{c|l}
  &\text{palette}\\ \hline
 X &U+A_I+L+R+P\\
 a=p &U+A_{I-S}+N_T+R+P+Q\\
 a=t-p &U+A_{I-S}+N_T+R+Q\\
 Y &U+N_J+Q+W
\end{array}                                                     \tag{1}
$$
A first loss at $X$ on departure $i$ is $A_i+L$, and the
corresponding gain from $Y$ is $A_i+R$. We make no further
assumption on first changes in $J$.

## The two comparisons

Throughout $p\le a\le t-p$, both endpoint distances are
below $q$. Hence $e=E(X,x)$ and $f=E(Y,x)$ are two and
three in some order, and all constant names are correct.
Let $u$ count errors on moved lists and $v$ on lists yet
to move. Thus $u$ counts surplus names on $S$ and missing
names on $T$, and $v$ counts omissions on $I-S$ and
surpluses on $J-T$.

Use brackets for truth values of membership in the palette
at $x$, with a bar for absence. Put
$$
             B=u+[L]+[\bar Q],\qquad
             C=v+[\bar R]+[W].
$$
By counting differences from $X$,
$$
                    e=2+[\bar P]-B+C .                         \tag{2}
$$
We claim
$$
         B,C\le1,\qquad v\le[L]+[\bar Q],\qquad
                            u\le[\bar R]+[W].                  \tag{3}
$$

First choose $w$ at rank $p$ with departures and arrivals
contained in those of $x$. If $c$ changes from $X$ to $w$
are undone at $x$, then $e-2+2c=E(w,x)\le3$, so $c\le1$.
Any two terms counted in $B$ can be covered by such a $w$
using (1), since $p\ge2$. Thus $B\le1$ and similarly $C\le1$
from $Y$.

Now choose $w$ at rank $p$ with both moves **disjoint**
from those of $x$. Its distance from $x$ is $p+a\ge2p>r$.
Since $q+r=n$, complementation gives $E(w,x)\ge0$.
If $c$ names change from $X$ to both vertices, then
$$
                          0\le E(w,x)=e+2-2c ,
$$
so $c\le2$. Cover all $v\le1$ errors by this choice.
The shared changes include these and the changes on $L,Q$,
giving $v+[\bar L]+[Q]\le2$. The disjoint comparison
from $Y$ gives $u+[R]+[\bar W]\le2$, proving (3).

## Four clean readings

At $e=3$ every first change towards $x$ from $X$ has
occurred, since an undo would require excess four in the
remaining distance below $q$. In particular $L$ and all
$A_S$ are absent. At $f=3$ similarly $R$ and all
$A_{I-S}$ are present.

There are **no errors on $I$**. Suppose a surplus occurs
there. Then $u=1$, $e=2$, $f=3$. By (3), $L$ is absent,
$Q$ present, $v=0$, and since $R$ is present, so is $W$.
Now $B=C=1$, hence (2) gives $P$ present. These four
names $R,P,Q,W$ and the surplus give offset $z(x)=3$,
since $z$ equals the number of the five names present
minus two plus the net surplus. An exchange within $J$
must gain at least $s-1$ names on the arriving list by
(3), while the gain capacity is $s+1-z(x)=s-2$.
An omission on $I$ is ruled out by complementation,
interchanging $X,Z$, $L,R$ and $Q,W$.

Exchanging within $I$ now forces $z(x)\in\{0,1\}$.
By parity $e=2$ gives $z=1$ and $e=3$ gives $z=0$.

In fact throughout the band $Q$ and all $N_T$ are present.
Otherwise take the first failing rank and a vertex $y$
missing one of these names. By (1) this is above $p$.
Take a predecessor $x$ removing an $I$ point and inserting
a $J$ point on the way to $y$, choosing the arrival away
from the missing name if it is on a point. The name was
present at $x$. Its loss undoes a change from $X$, so
$$
                  2\le E(X,y)\le E(X,x)+1-2 .
$$
Thus $z(x)=0$. Losing the entire departing $I$ list and
this name exceeds the loss capacity $s$. Complementing
gives absence of $W$ and all $N_{J-T}$.

Only $L,R,P$ remain in question. By the first-change
rule above and the offset, the possibilities are
$$
 \begin{array}{c|c}
   e=2& LRQ,\ RPQ\\
   e=3& RQ,\ PQ .
 \end{array}
$$
They form a path in the following order.
$$
                      LRQ,\quad RQ,\quad RPQ,\quad PQ .          \tag{4}
$$
Every step in the band already changes two full point
lists, so it stays put or moves one place in (4).

## Opposite orders

The readings at $x,-x$ differ, since the distance is $t$,
all lists are correct and $E(x,-x)\ge1$ by $m<r$ and
complementation. Moreover two neighboring choices $x,y$
cannot reverse the two readings at their opposites.
In such a reversal the readings would be consecutive,
giving excess one on the step and at both opposite pairs.
The exterior replacements $K\to V$ at $x,y$, where
$V$ is the remaining $m$-set, both have excess two by
complementation. Every changing name of the step would
stay constant under both replacements, since it
distinguishes each opposite pair. This contradicts
[simultaneous freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction).

Take a path in the band from a choice to its opposite.
For example begin at rank $p$, exchange within each pool
until the departures and arrivals are contained in those
of its opposite, then increase rank to the target.
The strict order of the two readings in (4) must reverse.
With steps of size at most one in each coordinate this
requires equality or a reversal on one edge. Both are
impossible, proving the theorem.
