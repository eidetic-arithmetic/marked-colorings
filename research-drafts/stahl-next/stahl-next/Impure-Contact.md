# An error forced by an ordinary contact

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Contact arrays](Contact-Arrays.md) ·
[Adjacent ordinary readings](Adjacent-Ordinary.md) ·
[Three exchanges](Adjacent-Three.md)

## Result

Under the hypotheses of the [adjacent-match theorem](Adjacent-Three.md#result),
$$
                    q+r=n+1,\qquad q\ge2r+1,
$$
in each central polynomial construction for each shortest
four-unit interval there is an edge $x\to y$ of the
[contact graph](Contact-Arrays.md#a-directed-graph) within
one of its faces for which **at least one of $y,-x$ has
an error**. Thus $x,-y$ are clean with the same ordinary
reading and the two complementary positions in that
contact cannot both be clean.

Call a contact pure if both targets $y,-x$ are clean.
In the [two arrays](Contact-Arrays.md#the-exterior-lists-of-one-edge)
the two internal steps have distinct change sets of size
$2s+1$. Hence for a pure contact the targets have the
two different neighbors of the original reading on the
eight-cycle of singletons and incident pairs. Indeed each
target has offset $1-z$ for original offset $z\in\{0,1\}$,
and so is ordinary. The natural lists change identically
on the two steps and each step changes just one residual
bit.

Assume every contact in the faces used is pure. We give
the modifications to the [six-coordinate proof](Adjacent-Ordinary.md#the-six-coordinates).
The two finite checks below are in [one script](pure_contacts.py).
Replay with

~~~sh
python3 -B pure_contacts.py
~~~

## Lower faces and the six-point grids

On a paired face a pure contact requires at least three
ordinary readings. Hence paired faces of dimension at most
four have no contacts at all by the
[two-reading bound](Nearest-Ordinary.md#a-smaller-restriction-on-the-two-sides).
All the [lower-dimensional arguments](Adjacent-Ordinary.md#paired-faces-of-diameter-two)
therefore apply.

For now assume ordinary diameter at most two on each side
of every paired face. This is automatic for $r\ge4$, and
we establish it below for $r=3$. As in
[one-step faces](One-Step-Faces.md#at-most-three-ordinary-readings-when-the-diameter-bound-holds)
there are at most three ordinary readings on such a face.
If there are three, a contact is possible only at the
middle of a path of three readings on the eight-cycle.

On a paired $J(6,3)$ with three ordinary readings we again
need one side where no proper subface contains all three.
Three singletons are immediate as in
[the six-point argument](Adjacent-Ordinary.md#three-readings-on-six-free-points).
Otherwise suppose both sides have proper subfaces with
all three. Take exactly the
[normalized grids](Adjacent-Ordinary.md#the-two-grids)
and the choices in the [original check](ordinary_grids.py),
with endpoints $1,2$ and middle $3$ in bit notation.
Use the same positions, the actual free triples on both
sides. The endpoint matching restrictions are unchanged.
Allow two clean readings of $3$ across sides at distance
two of their positions, a contact. For each such match,
require that at the two complementary positions on the
respective other sides one can insert clean $1,2$ in
one order or the other. Test an insertion against the
initial entries only. This uses the old insertion test
since only endpoints are inserted. Finally apply the old
[forced extensions](Adjacent-Ordinary.md#a-forced-extension)
from erroneous cells to clean middle readings. These
also insert only endpoints.

We add one more test for two erroneous cells at
different endpoint readings, across the sides at
distance two of actual triples. Suppose each surplus
point is present in the other triple. The two errors
are distinct and cancel two changes, giving excess
zero. Thus both steps to the complementary positions
are full, with the two original marks unmoved. This
case can occur only in the singleton normalization:
for two pair endpoints only $PQ$ can have an omission.

In the ordinary band the two erroneous singletons
must be $L,R$. Both targets have offset zero. On
each side, if clean the target has the original
singleton reading: correcting the old surplus uses
the extra loss. If erroneous it must read the empty
set with a surplus. Indeed the only other possibility
at offset zero is $PQ$ with an omission. But this
would require two residual gains while even with
the omission there are at least $s-1$ natural gains
and the gain capacity is $s$. The surplus must be
on a free point, since it is either the original
surplus or on the departing list. Test the two
possible clean insertions as before. If neither
works, try every pair of free surplus locations at
empty readings, checking them against the entries on
their own respective sides and against one another.
Equal surplus locations can be charged zero in the
last comparison since only nonnegative excess is
required there.

Among 80,000 choices the initial comparisons keep 17,328,
the pure-contact insertions keep 1,016 and the first
forced extensions keep eight. The two-surplus test
keeps none. This proves the required
proper-subface assertion. For $r\ge4$ the
[remaining cancellation argument](Adjacent-Ordinary.md#the-six-coordinates)
now applies unchanged.

## Singleton priority at three exchanges

Suppose $r=3$. On unpaired faces, when choosing a reading
present on only one side, **give singletons priority over
pairs**. This respects oddness and has no effect on the
span arguments involving paired faces.

As in [the boundary argument](One-Step-Faces.md#the-unpaired-vectors-at-the-boundary),
a vanishing positive sum of the signed ordinary choices
along a chain requires, up to exchanging sides,
$$
           a,\ bc\quad\text{chosen on the left},
   \qquad c,\ ab\quad\text{chosen on the right}
$$
for $a,b,c$ consecutive in the four-cycle. Use the largest
face of the chain, which must have diameter three, and
call the side of free rank three the left one. Exchange
$a,c$ if necessary. Take one witness for each of the four
choices in its chosen subface. There are two
[complete grids](Adjacent-Three.md#a-complete-grid), with
paths $a,b,c$ and $c,b,a$ respectively. In particular we
use the actual witness for the right-hand choice $ab$.

There is **no singleton $a$ anywhere on the right**.
Indeed the grid from $c$ towards $ab$ has, in at least
one column, three clean readings $bc$ obtained by removing
one of the three departures and adding the same arrival.
Each would have to be distance three from any $a$.
On six points this is impossible by uniqueness of a
complement. On seven points use the complementary triples
of the right-hand four-sets. The three triples occupy a
union of five points, leaving no triple disjoint from
all of them.

Consequently the position exactly opposite the right
$ab$ witness cannot read clean $a$. Such an $a$ would
have been an unmatched singleton in the subface where
$ab$ was chosen. Moreover the witness cannot have a
contact with a left $ab$. That contact would require
the two singleton targets $a,b$, with $a$ necessarily
on the left, again at the position opposite the witness.

## Final comparison at three exchanges

Use the two [simultaneous grids](Adjacent-Three.md#two-simultaneous-grids)
with their original conventions. The same orientation
tests for any nonincident pair and singleton on a paired
face, and the reversed orientation tests for the four
signed choices above. In the latter case first apply the
new singleton priority exclusion, checking only against
the left grid. In reindexed coordinates the right $ab$
witness has position $x$, the triple of right departures.
Thus discard $x=7$ or $x$ at distance at most one from
any clean $ab$ on the left grid.

Replace the first comparison of the original proof by
excluding exact ordinary matches and testing purity for
each adjacent ordinary match. At the two opposite
positions require that the two neighbors on the
eight-cycle can be inserted in some order. Test each
insertion against its own grid only, respecting entries
already there. Against any recorded entry require excess
at most the distance, true through distance three since
$r=3$. For comparison with a clean insertion this excess
is the reading distance, adjusted by $+1$ for an error
on an unmoved point or $-1$ for an error on a moved
point. Keep the second and third comparisons of the
original proof, namely the opposite excess and
common-list tests. The counts are as follows.

| Free points | Paths | Initial | After priority | After purity | After excess | After common lists |
|---:|---|---:|---:|---:|---:|---:|
| 6 | Same | 420 | 420 | 0 | 0 | 0 |
| 6 | Reversed | 420 | 42 | 0 | 0 | 0 |
| 7 | Same | 2940 | 2940 | 3 | 2 | 0 |
| 7 | Reversed | 2940 | 672 | 6 | 0 | 0 |

The same-path exclusion proves the diameter assertion
used for paired faces. The reversed exclusion prevents
cancellation of the signed unpaired choices. Now use
[the sphere argument](Adjacent-Three.md#the-sphere-argument)
including its small perturbation. This gives the
contradiction also for $r=3$.
