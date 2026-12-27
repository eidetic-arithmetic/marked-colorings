# The seventh unit and the six common names

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

A minimum-mass first failure at sixteen has **five or six units**.
We exclude seven by proving that a seventh mark still allows at
most one use of each transversal pair inside a six-mark block.
The two possible remaining profiles then fail a three-column test.

Use [the unit reduction](Lower-Units.md#theorem). At seven units
there is a marked Hilton–Milner center. Its exception and center
form a six-set $B$ whose six facets have the same palette $L$
of size six by [one-exception repair](repair.md#one-exception).
Every member of a class in $L$ uses at least two points of $B$,
by intersection with all the facets. Write $V$ for the ten
outside points and $v$ for the single mark there. Classes are
maximal. There are eight names outside $L$.

## Two columns with a repeated point

Fix two points $a,b$ of $B$, and let $T=B-\{a,b\}$.
**Some $T+i$ with $i\in V$ uses at least five names in $L$.**
This extends the [six-unit witness](Fourteen-Columns.md#a-witness-outside-the-ordinary-restriction).

Otherwise assign each $i\in V$ to a name outside $L$ serving
$T+i$, and assign $v$ to two distinct such names. These choices
exist because the respective demands are five and six. The assigned
block of a name is the set of points assigned to it. All blocks
have size at most five. Indeed the name is absent from $T+a$, so
it has a member disjoint from that facet by maximality. To meet
all the assigned sites this member contains the whole block.

The five-sets in $V$ and the two columns $X+a,X+b$ for four-sets
$X\subset V$ have only the eight outside names. They need one
and two respectively, increased by one when using $v$. Every use
of an assigned name here contains its assigned block.

If a block is just $\{v\}$, remove its name and cancel the extra
demand. This leaves seven names with the ten points assigned once
each, in disjoint blocks of size at most five. This is impossible
by the [two-column proof](two-hm.md#two-columns-with-a-name-lost-at-each-point)
starting at the block assignment. Its assumption that every name
appears on an ordinary five-set is used only to bound the block
sizes, already proved here. In particular unused names present
no problem.

Otherwise both blocks at $v$ have size at least two. Call the
blocks of size at least two repeated, let $r$ count them and
let $s$ be their union size. They overlap only at $v$, once.
There are $10-s$ singleton blocks and
$$
                        h=s-2-r
$$
free names. On the union avoid containing any whole repeated
block. Only these $h$ names can serve. Outside the union, each
additional point permits just one further name.

The following two tests exhaust the block sizes.

1. If $h+(8-s)_+<5$, use the union padded to eight if needed.
   Find disjoint four-sets $X,Y$ avoiding whole repeated blocks,
   with $v\in Y$. Then $X+a,Y+b$ require five distinct names.
2. Otherwise $s\ge9$ and $h=5$. Indeed $r\ge2$, and $s=10$
   requires $r\ge3$ since two blocks overlap. Work inside the
   union, always avoiding whole blocks. Join ordinary four-sets
   $X$ avoiding $v$ to four-sets $Y$ containing $v$ by disjointness.
   Across an edge the two column palettes at $Y$ are exactly the
   complements in the five free names of the **opposite** column
   palettes at $X$, by the demands three and two. Thus both
   palettes at $X$ propagate unchanged along even paths.
   Find an $X$ connected to a disjoint ordinary $X'$ and a
   neighbor $Y$ of $X$ disjoint from an allowed five-set $Z$.
   The two palettes at $X$ are disjoint by comparison with $X'$.
   The two complementary palettes at $Y$ therefore cover all
   five names, leaving none for $Z$.

For the finite choices run `python3 -B lower16_block.py`.
The [checker](lower16_block.py) orders the first two block sizes
and independently the remaining sizes. Each is between two and
five. Their sum is $s+1$, between $r+3$ and eleven, so $2\le r\le5$.
Allocate consecutive fresh points to each block after placing
$v$ in the first two. This represents every system up to relabeling.
There are 47 direct splits and eight propagation cases. The latter
search simply grows the list of ordinary vertices by all two-edge
steps, starting at each possible $X$. This proves the witness.

## Paying for a pair only once

Each pair in $B$ is transversal to at most one class. Indeed a
class with such a pair belongs to $L$, since it contains all
extensions of the pair. It misses every extension of the
complementary four-set outside $B$. Two such classes contradict
the witness.

Consequently there is just one marked HM class. The marked HM
classes at seven units [share a block](ordinary-paths.md#counting-classes-at-marked-centers),
and any two have a common transversal pair. In the notation of
[the profile test](Lower-Units.md#exhaustion) we now have
$k=1,h=0$. Only $(j,r,k,h,a)=(5,3,1,0,0),(5,3,1,0,1)$ survive,
where $a$ here counts ordinary HM classes.

In fact every other large class has four common exception points,
apart from the possible ordinary HM. In the first row the original
room after charges is
$$
                 5187-5\cdot429-209-8\cdot292-468=29.
$$
A class with fewer common points costs at least $348-292=56$
extra. In the second row delete the ordinary HM center with its
class. Its one possible loss gives room
$$
                 3003+1-5\cdot270-125-7\cdot180-240=29,
$$
less than the extra $215-180=35$.

At most **two large classes belong to $L$**. Every transversal
pair of a class in $L$ lies in $B$, since otherwise some extension
uses at most one point in $B$. The five pairs at the HM center
are taken. Each further large class in $L$ needs the four edges
from one point to all others on the remaining five points.
Two such stars share an edge.

## Three columns on ten points

There are nine large classes, so at least seven outside $L$.
At most four large assignments have center outside $B$, since
the weight there is one and there are just three excesses.
Hence at least three large classes outside $L$ have centers
in $B$. Choose three columns in $B$ avoiding their centers.
On these columns over four-sets of $V$ those three classes
contribute at most twelve sites each by the
[exception bound](heavy.md#two-four-sets-suffice-above-triangle-size).

Each of the other five outside names contributes at most **252**.
Partition $V$ uniformly into five ordered pairs. Use the five
four-sets formed by consecutive pairs around the circle, read
in steps of two so neighboring rows are disjoint. In these
rows a name used in at least two columns forces both adjacent
rows empty. Its row counts sum to at most six. Indeed two
multiple rows are nonadjacent and exclude all other rows,
one gives at most $3+2$, and no multiple row gives at most
five. Each row is uniform among 210 four-sets, giving
$6\cdot210/5=252$ by expectation.

Total supply is therefore at most $5\cdot252+3\cdot12=1296$.
Demand is $3(2\cdot210+84)=1512$, since 84 rows contain $v$.
This contradiction completes the proof. The same checker
replays the profile filter, both margins and the five-cycle count.
