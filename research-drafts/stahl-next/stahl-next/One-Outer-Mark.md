# Excluding equality below three times the first threshold

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Two marked outer ranks](Two-Outer-Marks.md) ·
[Empty rows](Empty-Rows.md)

## Result

In a minimizing extension of a saving in the
[actual marked setting](Opposite-Slices.md#two-distances),
$$
                      q+r=n\quad\Longrightarrow\quad q\ge3r .
$$

Suppose $t=q-2r<r$, so $t\ge3$ by
[three ranks](Three-Ranks-Winding.md#result).
Use any [full shortest four-unit interval](Full-Four-Interval.md#result)
oriented with offsets one, and the notation of
[the two outer ranks](Two-Outer-Marks.md#result).
Exactly one outer rank has a mobile empty.
By reversing the roles of $I,J$ assume it is
the lower rank. The upper rank has no empty
reading. Indeed a clean empty needs a surplus
at each same-rank neighbor and the
[outer list](Next-Ranks-Surplus.md#preliminary-list)
also excludes leaves and static empties.

Recall one fact about the lower rank. If a
point $i$ is used as the mark of a mobile
empty, **every choice missing $i$ on that
rank is a mobile empty**, possibly with a
different mark. This is the
[outer mark rule](Three-Ranks-Surplus.md#the-available-states).
It holds trivially if all choices are mobile.

## A lower mark on I

If any lower mobile empty has mark in $I$,
the [cone to the upper rank](Outer-Empties.md#a-cone-from-a-mobile-empty)
gives clean $R$ there. This singleton is
isolated among the upper states without
empties, so the whole upper rank is clean $R$.

In this event all lower marks are in $I$.
For any mobile empty $x$ the opposite reads $R$,
so $g(x)=E(xK,-xK)=0$. The exterior first
steps are full with [common lists and repeated gains](Central-Orientation.md#opposite-choices).
The repeated gain at $x$ is $Q$ for a mark
on $I$, and belongs to $LP$ for a mark on
$J$. Indeed the excess to $Y$ in the former
case and $X$ in the latter is three, so each
cell must hit a difference to that endpoint.
Besides the possible loss of the surplus the
only unprotected candidates are $Q$ and
$L,P$, respectively.

Two adjacent lower mobile empties $x,y$
cannot have marks in different pools. At
most one mark moves. Since the two errors
are different, at least one has to move
by the step bound. So the internal step
has exactly $2s$ differences. These persist
on a common exterior step, avoiding the
possible loss row of the stationary surplus.
Indeed the only unprotected internal name
at each start is its own surplus. Also
avoid the at most two common gain columns
of either side's repeated gain in the
other array. The two new differences
contradict the step bound.

If some $I$ mark and some $J$ mark were
used, the two sets of lower choices missing
the respective marks would both consist
of mobile empties. These sets are connected
and intersect. This contradicts the preceding
exclusion of neighboring marks in different
pools.

Now fix a used $i\in I$. On all choices
$x$ missing $i$ on the lower rank we have

* a mobile empty on some point of $I$,
* an opposite reading $P,L,R,PR$ or $LR$,
* repeated gain $Q$ at $x$ whenever the
  opposite is a singleton.

This description propagates up the ranks
by the [assignment $Q$ argument](Two-Outer-Marks.md#propagating-the-assignment-q).
The only change is that the mark need not
be the point $i$. Given a target $y$ missing
$i$, choose a predecessor $x$ also missing
$i$ so that the step $y=x-h+l$ avoids all
marks at $y,-y$ as in that proof. The mark
at $x$ automatically stays absent, since
$l\in J$. The step therefore gives the same
surplus or its leaf at the target, and all
the local tests apply with the mark of $x$.
They force the same surplus and the displayed
properties. Propagation to the upper rank
contradicts the absence of mobile empties
there.

## A cone for a fixed subset of J

All marks on the lower rank now belong to
$J$. Write $S=x\cap J$ there, so $|S|=r$.
If any choice with this $S$ is a mobile empty,
every choice with this $S$ has the same state.
Indeed exchanges inside $I$ can neither insert
the mark nor produce a new one in $J$.
Call such $S$ marked, write $i=f(S)$ for
the missing mark, and $\eta\in N_i$ for
the surplus.

For any $J$-subset $T$ satisfying
$$
                  S\subseteq T,\qquad i\notin T,\qquad
                  |T|-r<r,\qquad |T|\le q-r ,
$$
**all choices with $J$-subset $T$ have one
of three states**. They are the empty with
surplus $\eta$, the leaf $L+\eta$, and clean $L$.

Induct on $|T|$. For a new target choose
a predecessor by removing a point of $T\setminus S$
and inserting a point of $I$ avoiding the
target's possible mark. Thus in the forward
step no surplus can mark the departure.
From the empty or leaf the step bound
and [row rule](Empty-Rows.md#the-row-rule)
give just the three states. In detail, from
the leaf the old mark stays missing. To
correct the surplus and change the reading
would need a new error on a moving list,
with reading distance at most one from $L$.
There can be no such omission on the arrival.

From clean $L$ a clean pair is impossible
by comparison to a lower choice at $S$,
taking its $I$ part to contain that of the
target. The distance is $|T|-r<r$ and
the stationary $\eta$ plus the two reading
names give excess three. A triple with
omission is excluded likewise even with
one list saving. A moving omission at
$PQ$ already has three reading differences
from $L$. A clean empty needs a surplus
at its neighbor. Finally a surplus at
$L$ on a different point of $J$ would
also give excess three from the original
empty, since both surplus points are missing
at both positions. This proves the assertion.

## Two disjoint marked subsets

Call two disjoint marked $r$-sets $S,T$ in
$J$ reciprocal when $f(S)\in T$ and $f(T)\in S$.
No such pair exists. Take an increasing chain
from $J$-subset $S$ to $J\setminus T$ on
the upper rank, removing points of $I$
one at a time. Its opposite chain starts
from $T$ in the reverse direction. Throughout
the interior, each side uses its three
states from the cone just proved. No leaf
can occur there. A leaf against clean $L$,
the empty or another leaf gives negative
excess. Thus the lower empty at $S$ must
remain that empty on every interior rank,
since changing to clean $L$ with the mark
off the move would require two extra
changes. The same holds from $T$, giving
opposite mobile empties in the interior,
impossible. Notice that this exclusion
itself uses only $t\le r$.

If all lower $r$-sets of $J$ are marked,
take two uniformly random disjoint $r$-sets.
Each of the events $f(S)\in T$, $f(T)\in S$
has probability $r/(q-r)>1/2$, so some pair
is reciprocal. Otherwise let $D$ be the set
of all used marks. Some lower choice contains
$D$, hence $|D|\le r$. If it has at least
two elements, split $D$ into two nonempty
parts and extend them to disjoint $r$-sets
$S,T$. Each is marked since it misses a
used mark, and all its possible marks
are in the other set. This again gives
a reciprocal pair.

## The single remaining mark

There is just one mark $i\in J$, and every
lower choice missing it is the same mobile
empty by connectedness. Every upper choice
missing $i$ is clean $L$ by the fixed-subset
cone, taking any $r$-subset of its $J$ part.
Upper choices containing $i$ neighbor clean
$L$ on removing it within $J$. Thus they
read clean $L$ or $LQ$, by the outer list.

For every lower choice missing $i$ the
opposite therefore reads $L$ or $LQ$.
Against $L$ the repeated gain at the empty
is $P$, by the excess three to $X$ and
protection of $L$. This is precisely the
[assignment $Q$ propagation](Two-Outer-Marks.md#propagating-the-assignment-q)
with the two pools and their names reversed.
It gives mobile empties all the way up to
the upper rank, the final contradiction.
