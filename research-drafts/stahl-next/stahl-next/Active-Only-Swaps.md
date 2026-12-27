# Monochromatic swaps need only be checked between active misses

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## A closed-system theorem

Partially color the five-sets of twelve points with three colors,
different on disjoint sets. Use the
[exterior condition](Isolated-Exteriors.md#the-theorem) at active
misses. Namely, at a miss $C$ label each exterior pair by the
color of the other five exterior points, blank at a miss.
If a triangle has three different labels, call $C$ active
and require every vertex $t$ to see exactly two labels.
Write $a_C(t)$ for the missing label and require all exterior
pairs of unequal $a_C$ to be labeled.

Assume only the following swap condition. At each active $C$
and each $x\in C$, the points $t$ for which $C-x+t$ is
**active** have at most one color $a_C(t)$. There is no test
on exchanges to inactive misses.

**If the inactive misses pairwise intersect, at least 90
sites are missed.** There is no restriction on blank six-sets,
including those at active misses. Nor is there any limit on
disjoint partners of an active miss. We give a local extension
of the inactive hypothesis below.

## Two alternatives for an active exchange

Fix a four-set $A$ and write $C_t=A+t$. Let $Z$ be the
points giving active $C_t$. The following description does
not assume anything about disjoint inactive misses.

For $t,u\in Z$ distinct, the colors $a_{C_t}(u)$ and
$a_{C_u}(t)$ agree. Indeed the incident label sets at these
two vertices are the same palette, on the complement of
$A+t+u$. By the swap condition all these pair colors on $Z$
are the same $i$ when $|Z|\ge2$. Write $j,k$ for the other
two colors, and put
$$
    J_t=\{v:a_{C_t}(v)=j\},\qquad K_t=\{v:a_{C_t}(v)=k\}.
$$
These are nonempty and avoid $Z$.

**Either $J_t=J_u$ and $K_t=K_u$, or the two unions
$J_t\cup K_t$ and $J_u\cup K_u$ are disjoint.**
First, a point $v$ in $J_t\cap K_u$ is impossible.
The five-set outside $A+t+u+v$ would have color $k$ by the
exterior pair $u,v$ at $C_t$ and $j$ by $t,v$ at $C_u$.
Likewise $K_t\cap J_u$ is empty.

Suppose $w\in K_t\cap K_u$ and $v\in J_t-J_u$. Thus
$a_{C_u}(v)=i$. Put $B$ outside $A+t+u+v+w$.
At $C_t$ the representatives $u,v,w$ give colors $i,j,k$
on the corresponding extensions of $B$. At $C_u$ the pair
$v,w$ gives color $j$ on $B+t$. Now $B+u,B+t,B+w$ give
three colors and force $A+v$ active. This contradicts
$v\notin Z$. By symmetry a shared point of one group
gives equality of the other, then of both, as asserted.

In the disjoint alternative every $v\in J_t\cup K_t$ gives
an inactive $C_v$. Indeed the extensions of $C_t$ and $C_u$
at $v$ have different assigned colors, so their common facet
$C_v$ is missed, and $v\notin Z$. In particular the different
pairs $(J_t,K_t)$ partition their supports into disjoint
pieces of size at least two outside $Z$. If all active
profiles avoid $511$, each such piece has size at least
three. Two distinct pieces then require $|Z|=2$ and two
profiles $421$, with the common pair color on the class
of size four.

## Closing the transitions

Take a state $(C,B)$ with $C=A+t$ active and $B$ outside
$C$ and three representatives $u,v,w$ at $C$, of colors
$i,j,k$ respectively. Thus $B+u,B+v,B+w$ have these
three colors. The following claims use intersection of
inactive misses.

First the disjoint alternative above is impossible. In
that alternative take $u\in Z$ and $v\in J_t,w\in K_t$.
Then $A+v,A+w$ are inactive. If $B+t$ is colored, its
color must be $i$, since either other color forces one
of $A+v,A+w$ active by the three witnesses at $B$.
But the color $i$ would make $v,w$ representatives of
different colors at $C_u$, by $B+v,B+w$ and the exterior
triangle on $t,v,w$. This contradicts the disjoint
alternative. If $B+t$ is active, the three representatives
$u,v,w$ at that member force $A+u,A+v,A+w$ all colored.
Thus $B+t$ is inactive, disjoint from both $A+v,A+w$,
a contradiction.

For any state, if $B+t$ is inactive at least one of
$A+u,A+v,A+w$ is missed. Otherwise their three colors
would force activity. None of them can be active, since
the equality alternative for that active exchange would
give $B+t$ its exchange color. This too contradicts
intersection of inactive misses.

Consequently every deletion gives precisely a swap or a
crossing, by the following rules.

* If $B+t$ is colored $i$, the extensions by $t,v,w$
  force $A+u$ active. The equality alternative ensures
  that its exterior classes replace $u$ by $t$ in the
  same class. Conversely every active exchange is realized
  for **every** choice of the other two representatives.
* If $B+t$ is active, then $A+u,A+v,A+w$ are colored
  as indicated, giving the reverse crossing.

The first case permits extra inactive exchanges to other
colors. These are never used in either rule.

## From closure to ninety

Use the [signed cycle argument](Closed-Swaps.md#a-cycle-of-actual-transitions)
on these states. For every fixed $B$ of a state, **every**
extension of $B$ is colored or active. In particular at a
crossing the same holds at its reverse four-set $A$.
Thus all missed extensions used in the
[product and layer count](Monochrome-Swaps.md#products-of-swap-components)
are active. To detail the transfer, define lists there using
only active exchanges. They commute in different colors by
simultaneously changing representatives at $B$. A missing
swap to a representative gives a crossing by the above rules.
Therefore two partial list colors are impossible by
the same two-crossing argument, and every nondistinguished
factor is full. At a crossing the lists of the shared point
are precisely the missed extensions of the two four-sets
apart from that point. All these extensions are active.
Thus the [transfer counts](Monochrome-Swaps.md#counting-the-layers)
and [rank-five test](Monochrome-Swaps.md#the-finite-test-at-rank-five)
apply unchanged. An odd alternating count gives an odd
crossing walk and hence 90 misses.

For even alternating count erase the active transitions by
[the kernel deletion](Closed-Swaps.md#using-the-parity).
On a blank extension of an active miss use the
[virtual witness bit](Isolated-Exteriors.md#an-erasure-with-incomplete-rows).
The two complementary labels guarantee its existence, so
the split equation used in the erasure still holds. Edges
between active and colored sites vanish after erasure,
and an active end at a blank pair admits zero flag since
the two exterior colors agree. The transfer from distinct
doubletons to different singletons stays entirely among
inactive rows. Hence the [matching accounting](Singleton-Transfers.md#keeping-active-rows-in-the-matching)
works with zero cost beyond the basic mark at every active
site and the same bound $6086$ in units of $1/600$ at every
inactive site. This is short of the necessary total by at
least 146, a contradiction.

## A local extension

It suffices instead that at any inactive miss the blank
pairs corresponding to other inactive misses form a matching,
and that no two disjoint inactive misses with unused pair
$pq$ both have a common labeled neighbor of $p,q$ supplying
two different labels exclusive to their respective endpoints.
Here exclusive means that the label at one endpoint is
absent from the entire incident palette of the other.

Indeed in the disjoint alternative $B+t$ was disjoint from
two inactive sites with unused pairs sharing $u$. This
violates the matching condition. In the remaining argument
where $B+t$ is inactive, the matching condition permits only
one missed exchange, say $A+u$. The unused pair is $vw$.
At $A+u$ the common neighbor $t$ supplies the two labels
on $B+w,B+v$. At $B+t$ the common neighbor $u$ supplies
the same labels on $A+w,A+v$. They are exclusive at both
ends by the colored extensions at the opposite miss. This
violates the second local condition and proves closure.
