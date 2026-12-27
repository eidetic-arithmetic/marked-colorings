# The first three-unit witness stays two steps inside the doubled diameter

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Even witness distance](Even-First.md#result) ·
[Two separated sets](Two-Separated-Sets.md#the-connected-family-theorem) ·
[One bit on the proper slice](One-Bit-Slice.md#the-exact-slice)

## The bound in every parity

Suppose $W+3$ intersecting families on the $(n-1)$-sets
of $2n$ points meet demand $1+e(C)$ with nonnegative
integral point weights summing to $W$. For any
[monotone complementary extension](Cut-Paths.md#an-integer-inequality-on-every-path),
let $r$ be the least Johnson distance of two $n$-sets
whose Hamming distance exceeds the total weight of their
symmetric difference by at least three. Then
$$
                             3\le r\le\lfloor(n-2)/2\rfloor .
$$
The distance exists by complementing an $n$-set.
[Strict localization](Strict-Half.md#strict-localization)
and [the even case](Even-First.md#result) leave $n=2r+1$
with $r=2p+1$ odd. We may take $p\ge3$ by the
[prices through rank ten](Four-Exchanges.md#the-price).

## The two internal ranks

Use the [one-bit notation](One-Bit-Slice.md#the-two-neighboring-balls)
after equalization. Now $t=r+1=2p+2$. Take all internal
choices with $|C\cap J|=p$ or $p+1$, and take exterior
choices $\beta$ removing $p$ points from $K$ and adding
$p$ from $V$. Put $Z=C\beta$.

The first ball in the two comparisons has radius $p$.
From either internal rank it reaches ranks one and $r-1$
even preserving the membership of any prescribed point.
As in the even case the lists at every $Z$ are exact and
$$
                       |g(Z)|=2sp+a(Z),\qquad a(Z)=0,1 .
$$
Exceptions $a=0$ satisfy
$$
       m(\bar D)=1-b(Z) \qquad (d(C,D)\le p-2)                 \tag{1}
$$
for every proper $D$. We need the same forced entries as
before. At an exception,
$$
                  b(Z)=1\ \Longrightarrow\ g_L(Z)=1,\qquad
                  b(Z)=0\ \Longrightarrow\ g_R(Z)=1.           \tag{2}
$$

First suppose $b(Z)=1$ and $|C\cap J|=p$. For a first
neighbor $D$ between $I$ and $C$ the calculation in
[the even proof](Even-First.md#an-exception-forces-one-specific-name)
applies with $d(Z,DV)=(p-1)+(p+2)=r$. Again this interval
has excess three. Its last steps on the internal block use
the natural lists and the extra $M$. There are $p-1\ge2$
moves available on each side. Its first internal steps
keep $M$, change the two natural lists and lose one name
different from $L$, increasing the weight of $g$ by one.
At the new vertex $Z'$ we have $d(X,Z')=2p-1<r$, so
$3-2g_L(Z)\le2$.

Suppose instead $|C\cap J|=p+1$ and $b(Z)=1$.
If $g_L(Z)=0$, take one step to $Z'=C'\beta$ by going
down to internal rank $p$. If $a(Z')=0$, equation (1)
forces $b(Z')=1$ since $p-2\ge1$. The equal weights of
the $g$ words and the $2s$ list changes then force
$g(Z')=g(Z)$, contradicting the preceding case.

Thus $a(Z')=1$. There is room for exactly one added entry
of $g$, and the $M$ bit stays one. Comparison with $X$
at distance $2p=r-1$ forces $g_L(Z')=1$ as before. So the
only extra change is a **gain** of $L$ in the actual
palettes. On this full edge the offset grows by one and
the two offsets sum to one, giving $z(Z)=0$. But
$E(X,Z)=2$ since $g_L(Z)=0$ and $b(Z)=1$. Hence the
offset at $Z$ has the same parity as $z(X)=1$, a
contradiction. This proves the first implication of (2).
Reversing and complementing the original interval gives
the other one.

## A connected family and the exterior count

For $\epsilon=0,1$ take all internal choices admitting an
exception with $b=\epsilon$ at some exterior choice.
These two sets are at distance at least three. If two
choices have distance at most two, they have a common
proper choice within one step of both, and (1) gives
incompatible values there. Apply the
[connected family theorem](Two-Separated-Sets.md#the-connected-family-theorem)
to obtain a nonempty connected complementary family
$\mathcal C$ avoiding one set.

Call an exterior choice regular if $a=1$ throughout
$\mathcal C$. Two nonregular choices cannot have both
disjoint removals and disjoint additions, since their
exceptions have the same $b$ and by (2) share an entry
of $g$. This would cost at least two changes below the
baseline at distance at least $2p$, against the
[long-distance lower bound](One-Bit-Slice.md#the-exact-slice).
Consequently the regular density is at least
$$
                             \frac{p+2}{2p+2}.
$$
Indeed under a uniform bijection from $K$ to $V$, the
$p$-sets of $K$ for which removal and addition of their
images is nonregular form an intersecting family. Apply
Erdős–Ko–Rado and average over the bijection.

## The last path

In the product of two copies of $J(2p+2,p)$ the full degree
is $B=2p(p+2)$ and the adjacency eigenvalues are at least
$-2p$. Thus as in [the path argument](Even-First.md#a-three-step-path-and-a-common-center)
the average degree among regular vertices is at least
$$
       (B+2p)\frac{p+2}{2p+2}-2p
         =\frac{p(p^2+3p+4)}{p+1}.
$$
For $p\ge3$ this exceeds both $4p+2$ and
$2Bl/(B+l)$ with $l=2(p+2)$. Hence some regular edge
$vw$ has regular degrees above $l$ at $v$ and above
$4p+2$ at $w$. Otherwise the vertices above $4p+2$ have
neighbors only among those of degree at most $l$.
If the two counts are $h,j$, their combined degree sum
is at most $\min(Bh,lj)+lj\le2Bl(h+j)/(B+l)$.

As before, three regular neighbors $x,y,z$ of $v$ can be
chosen with disjoint exchanges by the bipartite matching
theorem since the exchange graph has maximum degree $p+2$.
Choose $x$ avoiding the step to $w$. Each used pair
excludes at most $p+(p+2)-1$ steps at $w$. Thus a path
$x,v,w,u$ of length three using only regular vertices
and disjoint exchanges exists.

The [two bit comparisons](Even-First.md#two-distances-for-the-remaining-bit)
now apply without change. Regular words are constant on
$\mathcal C$ and change in at most $2s$ places along each
regular edge. Length three forces a constant bit at $x$,
and length two through $v$ forces $y,z$ to have equal
constant bits and also to be opposite after complementing
the internal choice. This contradiction completes the
proof.
