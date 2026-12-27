# A rank test for all loss rows to be full

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[One row and one extra name](Five-One-Row.md) ·
[Endpoint arrays](First-Five-Units.md#a-zero-on-the-exterior)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
use any complementary monotone extension and let $r,q,t$
be the first distances attaining excess three, four, five.
Set $m=n-t$. Suppose $m<q$ and there is an integer $p$
with
$$
          2\le p<r,\qquad t-p<q,\qquad m<2p<t .             \tag{1}
$$
On **every** shortest five-unit interval orient $X=IK$,
$Z=IV$ high, with $Y=Z^c=JK$ the other endpoint. Then
all common loss rows at $X,Z$ have full size $s$.

In particular one can test
$p=\min(r-1,\lfloor(t-1)/2\rfloor)$ alone. The result
allows $m\ge r$ and does not require minimization.
We prove it with an odd cycle at rank $p$.

## Two disjoint choices

Suppose a common loss row is short. The
[endpoint arrays](First-Five-Units.md#a-zero-on-the-exterior)
at $m<q$ give only single shortages and full gain columns
$B_j$. Use the notation of [one shortened row](Five-One-Row.md#the-extra-gain-on-an-outer-rank),
initially without assuming any common loss extra.
Write $D_i,H_i$ for the full loss lists at $X,Z$,
$A_i=D_i\cap H_i$.

Consider any $p$-set $S$ of departures and $p$-set $T$
of arrivals. At $x=X-S+T$ the [exact predictions](Three-Repeated-Names.md#closer-to-the-end-there-are-at-most-two)
apply. Indeed $E(X,x)\le2$ and $E(Y,x)\le3$, so equality
holds in both bounds. Undoing one first change from $X$
would give excess three at distance $p-1<r$, and from $Y$
excess four at distance $t-p-1<q$. As in the
[extra-gain argument](Five-One-Row.md#the-extra-gain-on-an-outer-rank),
the offset is one by exchanges in $J$. Thus $x$ gains
the $B_j$ for $j\in T$ plus one name $c(S)$ taking two
possible values and independent of $T$.

If $S,S'$ are disjoint, take disjoint arrivals too. The
two choices have distance $2p>m$, so their excess is at
least $-1$ by minimality of $t$ after complementation.
Each has made $2sp+2$ changes from $X$, and the change
sets therefore share at most two names. In particular
$$
      \left|\bigcup_{i\in S} D_i\ \cap\
                \bigcup_{i\in S'} D_i\right|
             +[c(S)=c(S')]\le 2 .                             \tag{2}
$$

The one- or two-sets $D_i\setminus A_i$ pairwise intersect,
as in [splitting four repetitions](Three-Repeated-Names.md#splitting-four-prescribed-repetitions).
Without a common name they form a triangle with all three
edges present. One edge repeats since $t\ge5$. Put a copy
on each side together with one of the other edges on
each side. This extends to disjoint $p$-sets violating
(2). Thus there is a common $L$. At most one additional
name occurs twice or more, since two such names have
disjoint occurrence sets and can also be split across
two disjoint $p$-sets.

## A cycle through three prescribed points

Suppose a secondary name occurs at three different points.
For every disjoint pair $S,S'$ of $p$-sets each meeting
this triple, (2) requires $c(S)\ne c(S')$.

Choose $2p+1$ points including the triple and arrange
them on a circle with successive gaps $p,p,1$ between
the three marked points, counting edges. Every block of
$p$ consecutive points meets the triple. Shift a block
by $p$ positions at each step. It is disjoint from the
previous block, and after $2p+1$ steps it returns to its
start. The two values cannot alternate on this odd cycle.

Hence the only possible secondary repetition occurs at
just two points. The same applies at $Z$. If $a$ rows
are short the [count of remaining names](Five-One-Row.md#three-disjoint-choices-and-a-single-full-row)
now gives $2(a-1)\le a+1$, so $a\le3<t$. A full row
forces $c(S)$ constant by exchanging its point, as in
that proof. This rules out even a secondary pair in (2).
The same holds at $Z$, leaving $a=1$.

## The last row

The [exact readings](Five-One-Row.md#exact-readings-on-both-sides)
now hold at $p,t-p$. Only those two ranks are needed.
The extra letter at $t-p$ differs from $c(S)$ since
equality with the short point omitted on the lower side
would give opposite excess $-1$, whereas $m<q$ ensures
at least zero. Thus along a rank-increasing path avoiding
the short point this extra gain from $X$ must be lost.

The [extra-name obstruction](Five-One-Row.md#the-extra-name-cannot-be-lost)
applies verbatim. Indeed each vertex of this path is at
distances below $q$ from both ends by (1), and the outer
comparisons use rank $p$ from each end. On losing the
extra name, both point lists are forced to change too.
This requires offset one and odd excess from the high $X$
at the same vertex, impossible.
