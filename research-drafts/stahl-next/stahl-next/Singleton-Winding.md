# The ordinary-pair graph has an antipodal eight-cycle map

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Full shortest four-unit interval](Full-Four-Interval.md) ·
[Low exterior zeros](Low-Exterior-Zero.md)

## Result

Take a minimizing extension with $q+r=n$ and
a full shortest four-unit interval oriented
as in [low exterior zeros](Low-Exterior-Zero.md#result).
Call a central choice $x$ ordinary here if **both**
$xK,-xK$ read clean singletons or clean pairs.
Use the graph of these choices under one exchange,
and identify the reading cycle with $\mathbb Z/8$
in the following order.
$$
                       L, LR, R, PR, P, PQ, Q, LQ .
$$
Neighboring readings are equal or adjacent since
the moving lists already use $2s$ changes.

There is a map of the ordinary graph to
$\mathbb R/8\mathbb Z$ taking opposite vertices
to points four units apart and moving by **at
most one unit on each edge**. In particular if a
path of ordinary choices from $x$ to $-x$ is
followed by its antipodal image from $-x$ to
$x$, this loop winds an odd number of times.
It cannot be filled by cycles of length at most
seven within the ordinary graph.

Consequently, on every antipodal cube of internal
choices contained in the band, at least one corner
is not ordinary. Here one may take one point from
each of $q$ disjoint pairs, or any cube of
dimension at least two with opposite corners
interchanged by internal complementation and
with edges mapped to single exchanges.

## The orientation lemma

Write $H_x$ for the reading at $xK$. At $H_x=H_{-x}$
the reading is a singleton $a$ by
[low exterior zeros](Low-Exterior-Zero.md#result).
The [exterior arrays](Matched-Exterior.md#result)
have common losses $D_u$, common gains $G_v$ and
different gain extras $b,c$ on the respective sides.
The two neighbors of $a$ on the reading cycle
are $ab,ac$.

**For every ordinary neighbor $y$ of $x$ the possible
readings on its two sides satisfy**
$$
            H_y\in\{a,ab\},\qquad H_{-y}\in\{a,ac\}.
$$
When both remain $a$, the exterior arrays keep
their order by [propagation](Matched-Exterior.md#propagation).

Indeed suppose $H_y=ac$. The opposite reading cannot
also be $ac$, by the pair exclusion. Take any exterior
step from $yK$ to $yT$ where $T=K-u+v$. Put
$f=E(yK,-yK)$ and write $M$ for the names distinguishing
the two starts. Use the [two comparisons (1)](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).

If $H_{-y}=a$ then $f=1$ and no such step can
change a name in $M$. Thus $yT$ still has $c$ and
all the original internal list values at $yK$.
The step $xT\to yT$ now spends $2s$ changes on
internal lists and one on $c$. All other values
agree, forcing the $s+1$ gains $G_v+b$ from $yK$,
impossible at offset one.

It remains to exclude $H_{-y}=ab$. Here $f=2$,
and $M$ consists of all internal lists and $b,c$.
Every exterior step on either side must touch
$M$, since otherwise comparison with $xT$ or
$-xT$ requires changing two internal lists and
both $b,c$. Thus each step is full and touches
exactly one member of $M$. On opposite sides
in cells with different rows and different columns
the two members must coincide, by the second
comparison in (1).

That common member cannot be $b$. The first
side would gain $b$, and as before the entire
internal change and $c$ on $xT\to yT$ would
force the further gains $G_v$. Similarly it
cannot be $c$ by the second side. If it is an
internal name, both sides keep their values
on $b,c$, already giving two differences in
comparison with their respective $xT,-xT$.
Thus the one internal change must save a unit
on the moving lists. The steps comparing these
new vertices now have no room for any further
difference. So each side gains its whole $G$
list, of size $s$. The common internal name
must therefore be **lost** on both sides,
impossible since it has opposite starting
values. This proves the orientation lemma.

## Midpoints on the cycle

At a vertex $x$ with unequal readings take the
unique difference $d_x\in(0,8)$ congruent to
$H_x-H_{-x}$ in cycle notation. For equal readings
take $d_x=0$ if $ab$ is one step forward from $a$,
using the gain extra $b$ on the first side, and
$d_x=8$ otherwise. In all cases
$d_{-x}=8-d_x$.

Along an edge $x,y$ take the reading increments
$t,t'$ on the two sides, each in $\{-1,0,1\}$.
Then
$$
                         d_y=d_x+t-t' .
$$
For equal readings on either endpoint this follows
from the orientation lemma. For unequal readings
at both endpoints, failure requires passing from
$1$ to $7$ or conversely by a jump of two through
zero. That would interchange the two readings,
forbidden by the [exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension).

Now take
$$
                    m(x)=H_{-x}+d_x/2\pmod 8 .
$$
It changes by $(t+t')/2$ on the edge and satisfies
$m(-x)=m(x)+4$. This gives the map and the winding
statement by lifting along a path. The two halves
of the indicated loop have the same increments,
with each half summing to four modulo eight.
Every cycle of length at most seven has zero
winding since the increments sum to a multiple
of eight of magnitude at most seven.

Finally a cube loop is filled by squares and
backtracks, by commuting adjacent distinct
directions and canceling repeated directions.
An entirely ordinary antipodal cube would thus
contradict the winding statement.
