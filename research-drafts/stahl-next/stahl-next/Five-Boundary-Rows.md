# The boundary cannot carry a short loss row

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Orders at the boundary](Five-Boundary-Order.md#result) ·
[Rank test for full rows](Five-Row-Range.md#result) ·
[Ordering exterior ties](Five-Exterior-Order.md#theorem)

## The gap

In the [actual marked setting](Opposite-Slices.md#two-distances)
take any complementary monotone extension and let $r,q,t$ be
the first distances attaining excess three, four and five.
Write $m=n-t$. Then
$$
                   \boxed{\quad m<r\ \Longrightarrow\
                                        t-q\ge r .\quad}        \tag{1}
$$
There is no minimization or weight bound.

It suffices by the [exterior order theorem](Five-Exterior-Order.md#theorem)
to exclude $t-q=r-1$. Suppose this equality and put $p=r-1$.
Then $p\ge2$, $m\le p$ and $t=q+p\ge2p+2$. Take a shortest
five-unit interval. As $m<q$, the
[endpoint arrays](First-Five-Units.md#a-zero-on-the-exterior)
permit the orientation $X=IK,Z=IV$ high with $Y=JK=Z^c$.
At least one common loss row must be short by
[the full-row obstruction](Five-Boundary-Order.md#choosing-the-comparison-rank-after-seeing-the-vertex).
Consequently all common gain columns $B_j$ have size $s$.
Write $Q,W$ for the two remaining names on the gain side.
The loss lists at $X,Z$ are $D_i,H_i$ and their common
parts $A_i$ have size $s$ or $s-1$.

## A test for every departure and arrival set

Start at $X$ and take the rank $p$ position $x=X-S+T$.
Write $e_x=E(X,x)$ and $f_x=E(Y,x)$. Then
$$
                    (e_x,f_x)=(2,3)\quad\text{or}\quad(1,4).
$$
Indeed the sum is five plus twice the number of changes of
constant names and the individual bounds are two and four.
At the next rank the only possibilities are $(2,3),(3,2)$.
As usual at $f_x\ge3$ all first changes from $Y$ on the way
have occurred, and likewise from $X$ at $e_x=2$ on the two
ranks. Undoing one would exceed the bound on the remaining
distance. Thus at $(2,3)$ all first predictions are correct.

If $e_x=1$, $x,Y$ is a shortest four-unit interval.
Its endpoints have the same offset zero. Indeed at the
complementary distance $n-q=m+p\le2r-2$ an odd excess
is at most three, by splitting into two distances below
$r$. Thus the [four-unit centering argument](Opposite-Slices.md#endpoint-lists-at-four-units)
applies, and $Y$ is low. On **every** further exchange
toward $Y$ the new vertex has $e=2$ and the step is full.
Hence the new vertex is high. Also $x$ is missing at most
one name of $B_T$. Each such extension gains an entire
new $B_j$ and corrects all omissions in $B_T$, within the
gain capacity $s+1$.

If $e_x=2$, $x$ is itself high. Exchange a selected $J$
point for an unselected one. The step loses the entire
departing list since all unselected lists are absent at
both types of vertex. It gains at least $s-1$ names by
the preceding paragraph. The [capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
give $0\le z(x)\le2$, hence $z(x)=1$ by parity.

For each $(S,T)$ test $x$ itself when high. When low,
test any extension by one exchange towards $Y$. At the
test position, writing $S_*,T_*$ for the possibly extended
sets and $a$ for their size, we have

* $e=2$, $f=3$, $z=1$ and exactly $sa+1$ gains and
  $sa+1$ losses from $X$,
* all $D_i$ for $i\in S_*$ lost and all $H_i$ for
  $i\notin S_*$ present,
* gains exactly $B_{T_*}$ and one of $Q,W$.

## A color depending only on departures

The extra name in the last line is a function $c(S)$.
In particular when an extension is needed we may choose
its departure and arrival **after** fixing this color.

For a low start at rank $p$ and fixed next arrival, the
gains on all extensions agree by fullness. For a fixed
next departure, two different arrivals give adjacent high
positions already exchanging two full $B$ lists, so the
extra is again unchanged. Thus the choice of extension
is immaterial.

For fixed $S$, take two neighboring $T,T'$. If both
starts are high use the same $B$ comparison. Otherwise
take a common extension of the two, with arrivals
$T\cup T'$. This is a test for either low start and
retains the extra of any high one. Indeed losing that gain
would leave excess at most $2+1-2=1$ at rank $p+1$.
Connectivity proves the claim.

The common extension argument applies also to neighboring
$S,S'$ at a fixed $T$ whenever one start is low. If both
are high and the exchange involves a full common row,
the entire list on that row changes in one direction.
The high-to-high exchange can gain and lose at most $s$
names each, so the extra cannot switch. Thus **if there
is even one full common row then $c$ is constant**. The
transpositions involving that row generate all permutations
of $I$.

## An odd cycle leaves one short row

For disjoint $p$-sets $S,S'$ take disjoint arrival sets
of size $p$ too. Choose the extra moves, if needed, to
keep the extended sets disjoint on both pools. This is
possible since $t\ge2p+2$. The tests have distance the
sum of their ranks, greater than $m$, hence excess at
least $-1$ by complementing and using minimality of $t$.
Since both have excess two from $X$ their change sets
share at most two names. In particular
$$
      \left|\left(\bigcup_{i\in S}D_i\right)
                 \cap\left(\bigcup_{i\in S'}D_i\right)\right|
                         +[c(S)=c(S')]\le2 .                     \tag{2}
$$

This is exactly [the disjoint-pair bound](Five-Row-Range.md#two-disjoint-choices)
at the original rank $p$, and it holds also from $Z$.
For clarity the one- and two-name sets $D_i-A_i$ pairwise
meet. A triangle without a common name has a repeated
edge, so one can put a copy on each side and split the
other two edges, violating (2). Thus they share a name
$L$. At most one further name repeats, or one could
split both repetitions, again violating (2).

A secondary name occurring at three indices would force
$c$ to alternate on the [odd cycle through these indices](Five-Row-Range.md#a-cycle-through-three-prescribed-points),
impossible. Thus if $a$ rows are short, at least $a-1$
distinct secondary names occur at each end. They fit in
$a+3$ places with $L$ and its counterpart $R$ at $Z$,
since extra names at opposite ends are disjoint. Hence
$a\le3<t$. A full row now makes both colors constant,
so (2) rules out any secondary repetition at either end.
Therefore $2a+2\le a+3$, giving exactly one short row
$i_0$. Its extras are $L,\lambda$ at $X$ and $R,\rho$
at $Z$.

## The same extra at both starts

Write the two constant colors as $c_X,c_Z$. They must
agree. To see this take the same $S,T$ at both starts,
with $i_0\in S$. If both starts give high positions
there, use them. Otherwise make the same single extension
of both, arriving at rank $r$.

At the resulting positions at least one side is a test.
Writing $B,C$ for the resulting departures and arrivals,
the test at $X$ loses exactly $A_B+L+\lambda$ and gains
$B_C+c_X$, by the count and the inclusion of $i_0$.
At $Z$ the corresponding formula uses $R,\rho,c_Z$.
Even a side that is not a test satisfies this formula
up to **at most one further loss**. Indeed it has just
been extended from a high position. No old gain can be
lost, all first changes from that start have occurred
at rank $r$, and the newly gained full $J$ list exhausts
its gain capacity. This proves the assertion by the
bound three on excess at rank $r$.

If $c_X\ne c_Z$, compare the first palette with the
complement of the second. In the displayed predictions
each of the four extras on the loss side reads the same
in that comparison, as do the two on the gain side.
Only the point lists differ, on $2st-1$ names. The
possible further loss brings this to at most $2st$.
But these vertices are distance $t$ apart, so their
excess is at least one by $m<r$. This proves $c_X=c_Z$.
Call the name $Q$.

## No place to lose the extra

At **every** rank $r$ position from $X$, $Q$ is present.
Take any predecessor at rank $p$. If high it already
has $Q$ and cannot lose it on this extension. If low
the extension is itself a test. The same assertion at
$Z$ makes $Q$ absent at every position of rank $t-r$
from $X$. This is already impossible if $t=2r$.

Take an increasing path between those ranks never removing
$i_0$, for example with $i_0$ already removed at rank $r$.
On a step $x\to y=x-h+j$ losing $Q$, the
[extra-name argument](Five-One-Row.md#the-extra-name-cannot-be-lost)
works with our tests. From $X$ choose moves contained
in those to $y$, including $h,j$. From $Y$ choose moves
contained in those to $x$, again including $h,j$, by
using the complements of the tests from $Z$. Both
choices can be extended as necessary since the respective
ranks are at least $r$. In each comparison at most one
test change has been undone, since the remaining distance
is below $q$, the test excess is two and the final excess
from the relevant end is at least two. That undo is
already $Q$.

Thus $x$ has $A_h$ and lacks $B_j$, while $y$ lacks
$A_h$ and has $B_j$. Both lists have size $s$. The
additional loss of $Q$ makes the step full with offset
one at $x$. But losing a gain from $X$ forces
$2\le e_y\le e_x+1-2$, hence $e_x=3$. This is impossible
at the same offset as $X$ by parity. This excludes the
last short row and proves (1).
