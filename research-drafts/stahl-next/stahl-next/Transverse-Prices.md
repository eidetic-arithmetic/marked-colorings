# An extra four fifths per flag gives thirty-two

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube let $m$ count marks and $F$ count flagged
opposite pairs. Then
$$
                       m+\tfrac45 F\ \ge\ 32 .               \tag{1}
$$
Indeed [the 28 bound](Curl-Pressure.md#result),
[the sparse-flag cases](Sparse-Flags.md#two-cube-bounds)
and the [zero](Zero-Flags-Tight.md#result) and
[single](Single-Flag-Tight.md#result) flag theorems leave
just $(m,F)=(29,3),(30,2)$. We exclude these below.

Consequently in the [private active setting](Exclusive-Flags.md#averaging),
**at most eight tricolored six-sets suffice for 90 misses**.
An odd private component gives the result directly. Otherwise
use the row with $\beta=4/5,t=3/10$ there. Its entries are
bounded by $270+61r$. Summing $r$ gives $6s$ where $s$ counts
tricolored six-sets. Thus for $M$ the misses and $G$ the active
misses we have
$$
                900|M|+366s-270|G|\ \ge\ 30\cdot2772 .
$$
Here $900\cdot89+366\cdot8=83028<83160$.

## Finding a projection of price twenty-five

We use the [projection facts and notation](Sparse-Flags.md#the-projections-used-below).
In particular $s_i,t_i$ count marks and flags, and
$$
                   s_i\le m-24+2t_i-\epsilon_i
$$
where $\epsilon_i=1$ if any other flag count is odd and
zero otherwise. A slab of price twelve with at most three
flags on each axis has the following two possible lists
of (flags, marks).
$$
 \begin{aligned}
  P_{16}&:\qquad (2,4)^2,(0,4)^2,(0,0),\\
  P_{18}&:\qquad (2,4)^3,(0,3)^2.
 \end{aligned}
$$
Here powers denote multiplicities. For $P_{16}$ each folded
flag pair is adjacent along the absent axis. For $P_{18}$
each is nonadjacent. If the same two flags occur on some
axis in both slabs, each live direction of the first requires
at least two marks in the other, by the folded boundary.
This also holds on the shared axis itself.

We claim in each case that some flag-free direction has
size $m-25$, all flag-free directions are at most that
large, and **every** projection along such a largest
flag-free direction has combined price 25. The projection
sets the vertical bits to zero and repairs just the flags
in the two horizontal slabs.

### Three flags at 29

All flag-free sizes are at most four. If each were at most
three, the totals for flag counts $(3),(2,1),(1,1,1)$
would be at most $11+15$, $8+7+12$, $18+9$ respectively.
Thus there is a four. Projecting along it gives price at
most 25, and at least 25 by parity.

### Two flags at 30 on the same axis

Write $j$ for the flagged axis. Other axes have at most
six marks. Suppose a flag-free direction $v$ has size six.
Project along it. This is tight with both prices twelve.
The flags of $j$ either group together and vanish or project
to the same slab with no other flags of $j$, by the
[grouping observation](Sparse-Flags.md#the-projections-used-below).
Every originally flag-free transverse direction can gain
at most three flags per slab, hence at most two by evenness.
At least one shared flagged axis is required, so the slabs
are both $P_{18}$. Since all originally flag-free axes have
the same flags on both sides, the original $j$-flags must
group together and vanish. Exactly three of the other four
transverse axes gain flags. The last needs three original
marks in each slab, so has size six. Repeating the argument
along this last axis would group the same two folded flags
in two different directions, impossible.

If all flag-free directions have size at most four, then
all have size four and $s_j=10$. Project along $j$.
The two prices are twelve. The
[two-boundary argument](Few-Flags.md#the-cube-inequality)
gives combined price at most four per transverse direction,
a contradiction.

Now choose any flag-free $v$ of size five. We have price
at most 25. If it were 24, the two prices would again be
twelve. No doubled group could retain its two flags, which
would lose two units where only one can be lost. The rest
of the grouping observation uses just price equality in
each slab. Thus the same argument as for size six gives
two $P_{18}$ slabs and an originally flag-free direction
of size at least six, impossible.

### Two flags at 30 on distinct axes

Each flagged axis has size at most seven. Each other axis
has size at most five, and projecting along any five of
this kind gives combined price 25 by parity. Thus it remains
to rule out sizes $7,7,4,4,4,4$.

Project along one seven, writing $j$ for the other. Minimize
the boundary charge at the single vertical flag. This gives
combined price at most $23+2=25$, hence exactly 25. Write
$P,Q$ for the slabs of prices twelve and thirteen.
By the [two orientations argument](Curl-Pressure.md#profiles-with-flags-in-every-direction)
all five boundary groups are eligible. Indeed if only four
were eligible, both orientations would have to cost two.
Each choice would give a price-twelve slab. Reversing the
orientation toggles the flag parity in every direction of
each slab. Thus the price-twelve slab must switch sides and
all transverse flag counts would have to be odd.

Each eligible group has one original horizontal mark.
Exactly two such groups are charged, creating a flag on
each side, and all other groups preserve the original mark
count in combined price. On each four-mark axis $h$, outside
the boundary there are just three marks. These can supply
at most one more new group. By evenness in $P$, a charge
in $h$ thus gives a shared pair of flags, and without a
charge $h$ stays unflagged.

If the $j$-boundary is uncharged, there are two shared pairs
and two unflagged four-mark axes. In $j$ the original flag
uses two marks in another group, leaving four marks for
at most two additional groups. So $P$ is $P_{16}$ or
$P_{18}$. In either case some unflagged four-mark axis is
live in $P$. It needs at least three marks there and two
in $Q$, impossible.

If the $j$-boundary is charged there is one shared pair in
a four-mark axis $h$ and three unflagged four-mark axes.
Axis $j$ has two or four flags in $P$, by the same count
including the charge. Two gives $P_{16}$ and the same
contradiction. Four requires the single original flag to
project into $P$, so $Q$ has three flags in $j$. In $P$
the three unflagged axes have total size $12-4-2=6$,
and in $Q$ they thus have total size six as well. The
shared pair in $h$ forces at least two marks in each of
these directions in both slabs except possibly one.
Since each direction has four marks in total, the sizes
are all two. But the three folded flags in $j$ in $Q$
have at most two internal edges, as the folded four-cube is
$K_{4,4}$. In at least two transverse directions they have
three boundary groups, requiring three marks in each such
direction. Only $h$ has that many.

## The transverse profiles

For either total project along a flag-free direction $v$
of size $m-25$. This is tight with two slabs $P,Q$ of
prices twelve and thirteen respectively. On any transverse
axis with $t$ flags the projected count in either slab
is at most $\lfloor(s_v+t)/2\rfloor\le3$ by
[counting vertical marks](Light-Slabs.md#counting-the-original-marks-of-a-heavy-direction).
So $P$ is $P_{16}$ or $P_{18}$.

Let $s$ be the original mark count in that transverse
direction. There are two possible types of column, each
giving the (flags, marks) entry of $P$ and $Q$.

* If $P$ has no flags here, let $d$ count groups of doubled
  original flags. These vanish, since keeping two would
  decrease the combined price. Each original single flag
  projects into $Q$ and no new group occurs. For $b=t-2d$
  the entries are $(0,p)$ and $(b,s+b-p)$ for some
  $t\le p\le s-t$, since each slab has at least $t$
  original marks.
* If $P$ has two flags here, it has no unflagged extras.
  Thus all original flags group singly and project into
  $P$. Each remaining projected flag in $P$ is shared with
  $Q$. The entries are $(2,4)$ and $(2-t,s-t)$ by tightness.
  This requires $t\le2$, $s\ge4$ and $s_v\ge4-t$.
  Indeed each of the $t$ single groups needs at least one
  original horizontal mark on each side and a vertical mark.
  Each of the $2-t$ new groups needs two horizontal marks
  and two vertical marks. Extra original horizontal marks
  outside these groups may occur in $Q$.

We enumerate the five transverse columns with total original
marks 25 and flags $F$, subject to these conditions, the
directional bounds above, $s\ge\max(2,2t)$, and at least
sixteen marks in $Q$. In the presence of a shared pair
every live direction of $P$ has at least two marks in $Q$.

### Checking the price-thirteen slab

Except for the three rows below, **none of the resulting
profiles for $Q$ can occur with the indicated shared flag
pairs**. This also holds at $m=30,F=1$ with $s_v=5$, as
a separate check of the [single-flag case](Sparse-Flags.md#a-single-flag-at-30).
We include this extra line without using it in the proof.

Use [the generator](transverse_prices.py). In each row
discard the original column entries and sort the remaining
$(Q,P)$ columns in decreasing order, suppressing duplicates.
A largest flag count in $Q$ is one or two. Translating
one such flag to zero puts the largest set on axis zero
in the form $(0)$ or $(0,d)$ for $1\le d\le7$ in folded
four-cube coordinates. Use the
[five-cube formula](Matching-Squares.md#finite-reduction)
with that shape and no marked witnesses fixed. Impose
exact counts on every axis of $Q$. When both entries of a
column have two flags, they are shared. For $P_{16}$ every
flag on this axis in $Q$ must have another under translation
by the absent direction of $P$. For $P_{18}$ it must have
none under translation by any single transverse direction.
These are direct two-literal clauses on the flag variables.

The [ordered RUP checker](square_rup.cpp) derived the empty
clause in every case. The columns below count original
profiles, rows before discarding the original entries,
exceptions, new $(Q,P)$ tests, shape cases and checked
inferences.

| $(m,F)$ | Profiles | Rows | Exceptions | Tests | Cases | Inferences |
|---|---:|---:|---:|---:|---:|---:|
| $(30,1)$ | 7 | 7 | 0 | 7 | 49 | 61838 |
| $(29,3)$ | 13 | 28 | 0 | 28 | 166 | 202950 |
| $(30,2)$ | 30 | 46 | 3 | 43 | 301 | 355501 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B transverse_prices.py --checker /tmp/square_rup
~~~

## The three remaining rows

These are at $m=30,F=2$, with parameter $k=0,1,2$ and
the following columns apart from $v$.

| Original | $P$ | $Q$ | Multiplicity |
|---|---|---|---:|
| $(0,5)$ | $(2,4)$ | $(2,5)$ | $1$ |
| $(0,4)$ | $(2,4)$ | $(2,4)$ | $k$ |
| $(1,5)$ | $(2,4)$ | $(1,4)$ | $2-k$ |
| $(1,6)$ | $(0,3)$ | $(1,4)$ | $k$ |
| $(0,5)$ | $(0,3)$ | $(0,2)$ | $2-k$ |

Use [the graph of five-mark directions](Sparse-Flags.md#the-graph-of-five-mark-directions).
Its vertices are the $4-k$ originally flag-free axes
of size five including $v$. Join two if their square sum is
nonzero somewhere. The argument applies with **any** such
axis as $v$, and $k$ is determined by the original sizes.
Each vertex has just one neighbor by the first row of the
table. Thus $k=1$ is impossible.

Each edge has a shared pair in $P_{18}$, so its square sum
varies under every translation by a third axis. With $k=0$
the graph is two disjoint edges. Each edge has a third axis
adjacent to neither endpoint, contradicting the three-face
identity. With $k=2$ let $v,w$ be the two vertices and $h$
a four-mark axis. Each of $c_{vh},c_{wh}$ is supported on
four squares, with one $h$-mark on each. Toggling the four
$h$-marks kills both square sums and leaves $c_{vw}$
unchanged. This forces $D_h c_{vw}=0$ by the same identity,
again a contradiction. This proves (1).
