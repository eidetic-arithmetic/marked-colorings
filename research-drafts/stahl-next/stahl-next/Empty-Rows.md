# A moving surplus at an empty reading and its rows

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Forced empty readings](Forced-Empty.md) ·
[Step capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)

## Result

In the setting of [forced empty readings](Forced-Empty.md#result)
some empty reading in the band has a **surplus
on a missing point list**. This applies to every
full shortest four-unit interval oriented with
offsets one, when $q+r=n$ in a minimizing extension.

We use the notation there, in particular calling
$R$ with a surplus on a missing $I$ point and
$L$ with a surplus on a missing $J$ point leaves.
Every empty reading is clean, has a static
surplus, or has a surplus on a missing point.
Indeed an omission would give offset minus
two and violate the loss bound on an exchange
avoiding its possible mark. We call the third
kind of empty reading mobile.

## The row rule

At a mobile empty $x$ with surplus $\eta\in N_i$
on a missing point $i$, fix a departure $h\in x$.
Consider all $x-h+l$ in the band with $l\ne i$.
The following are the only two possibilities
for the entire row.

1. All these neighbors still have surplus
   $\eta$ and read empty or the leaf belonging
   to $i$.
2. All have the same surplus $\zeta\in N_h$,
   reading empty or the leaf belonging to $h$.
   If $x-h+i$ is in the band it too has $\zeta$,
   though it need not have one of these readings.

Here the leaf belonging to a point is $R$ on $I$
and $L$ on $J$. To check the alternatives first
take an individual neighbor. If $\eta$ persists,
the list of states permits only empty, the leaf
or $PQ$ with surplus. The last would require two
extra reading changes without any list saving.
Correcting $\eta$ costs one loss and hence needs
a saving on $N_h$, by loss capacity $s$. Thus
there is a surplus $\zeta$ on $N_h$, again with
only empty or the leaf possible by the gain
capacity $s+1$. Now the losses are
$(N_h-\zeta)+\eta$, using the whole capacity.
Every other neighbor on this row must retain
$\zeta$ by the [common lower palette](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
This proves the rule. At each fixed arrival
$l\ne i$, all leaves obtained on different
rows use the same reading, since the $s$
gains on $N_l$ leave just one free gain for
the whole column.

A static empty has the same rule with no
excluded arrival and only the unchanged
static reading in the first alternative.
At a clean empty, every departure $h$ gives
only the second alternative. Indeed the
loss capacity is $s-1$, forcing $\zeta$,
and the [clean-empty test](Three-Step-Faces.md#the-other-clean-vertices)
excludes $PQ$ with surplus. At a clean empty
the gain capacity is $s+2$ so we do not
assert the last column restriction.

## Why mobile empties must occur

Suppose otherwise. Two leaves of different
readings still cannot be adjacent. In detail,
start at $R+\eta$ with mark $i\in I$. To
reach $L+\zeta$ needs both marks on moving
points by the two reading differences, say
the move is $x-h+i$ and $\zeta\in N_h$.
Choose an alternative arrival $l\ne i$ in
the pool of $h$. Then $x-h+l$ still reads
$R+\eta$. Indeed if $\eta$ persists it
cannot read empty by hypothesis. If it is
corrected, the only possibility is clean
$R$ or another surplus on $N_h$ at $R$.
A clean empty cannot neighbor the leaf
along this move by the loss bound on
the reverse step, and a static empty
would cost too many changes. The pool
of $h$ excludes a surplus at $R$ there.
A clean $R$ would use $N_h+\eta$ as
losses, yet the step to $L+\zeta$ loses
$R$ on this same row. This exceeds the
capacity $s+1$. But the alternative leaf
could not neighbor $L+\zeta$, since the
two reading changes and the stationary
error $\zeta$ have just one list saving.
This proves the assertion.

A clean empty would now have only leaf
neighbors, by the row rule. It is impossible
on an outer rank by a move within the rank,
since leaves are forbidden there. At an
interior rank take a common arrival with
two departures from different pools. The
two neighbors are adjacent leaves with
different readings, impossible.

A static empty does not occur on an outer
rank by the [preliminary list](Next-Ranks-Surplus.md#preliminary-list).
Suppose it occurs at an interior rank.
All rows leaving this static state consist
entirely of leaves by the row rule. They
must all depart from the same pool, again
by taking a common arrival. More directly,
if a neighbor on some such row is a leaf,
then **every** neighbor with a departure
in the other pool keeps the static state.

Fix any static empty $x$ and move to an
outer rank along a path of steps in a
single rank direction. To see that a
direction preserving the static state
exists for the entire path, take first
a row $h$ at $x$ consisting of leaves,
if there is one. A step departing in the
other pool preserves the static state
and keeps $h$. At the new vertex $y=x-k+l$,
the row $h$ still consists of leaves.
Indeed $y-h+k=x-h+l$ is a leaf, using
the old row, and the row rule applies.
Thus we can repeat in this direction all
the way to an outer rank, impossible.
If no row of leaves occurs, take steps
toward either outer rank until encountering
such a row or reaching the rank. Both
possibilities have been excluded.

There would now be no empty reading at all,
contrary to [forced empty readings](Forced-Empty.md#result).
