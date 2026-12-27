# The two outer ranks cannot both carry moving surpluses

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The outer cone](Outer-Empties.md) ·
[One absent gain](Next-Ranks-Surplus.md#one-absent-gain-throughout-the-half)

## Result

In the [setting of empty rows](Empty-Rows.md#result)
put $t=q-2r$. For $t\le r$ the two outer
ranks cannot both have a mobile empty.
Thus when $q<3r$ **exactly one** of them
has a mobile empty by [outer empties](Outer-Empties.md#result).

We use $t\ge3$ and $r\ge3$ throughout.
For different surplus names a chain
through the band must meet a clean singleton.
We propagate the assignment of an absent
gain and then compare the two halves.

## One mark and two possible names

Suppose both outer ranks have mobile empties.
On either of them the [outer mark rule](Three-Ranks-Surplus.md#the-available-states)
applies. Indeed within one rank a departure
retaining the absence of the mark must
again give a mobile empty, with a changed
mark only on the departure, since there
are no leaves. The shortest-path argument
there shows that **every** choice missing
a mark used on its rank is a mobile empty.
There is a nonmobile choice on each rank
since two mobile empties cannot be opposite.
Marks on different outer ranks must coincide.
Otherwise take a lower choice missing its
own rank's mark and containing the other,
giving two opposite mobile empties.

Say the common mark is $i\in I$. Thus on
the half missing $i$ of each outer rank
we have one fixed empty reading with
surplus $\eta\in N_i$, fixed by connectedness
and the step bound. We allow different names
on the two ranks. On the half containing $i$
the states are ordinary singletons or pairs
or $M_\zeta$ at $PQ$ with $\zeta\in N_i$
distinct from the surplus name **on that
rank**. Indeed exchange out $i$ in its
own pool. At $PQ$ with an omission, both
errors must save a change, since that step
has two reading differences and even
parity at two low choices. The preliminary
outer list and opposition to a mobile empty
exclude all other states. For $M_\zeta$
the omission must also differ from the
surplus name on the **opposite rank** if
we want the two changes to save two at
opposition. We check this next.

### The case of a shared error

Write $x$ for a mobile empty with surplus
$\eta$ and $-x$ for its opposite, and put
$g(x)=E(xK,-xK)$. A clean pair at $-x$
gives $g(x)=1$, a singleton gives zero.
At $M_\zeta$ we have zero if $\zeta\ne\eta$,
but **two** if $\zeta=\eta$. This latter
case can arise in the preliminary count
only when the two outer names differ.

In fact if the names differ, every choice
on either outer rank containing $i$ lies
at distance less than $r$ from a clean $R$
missing $i$. Take any increasing chain
of ranks from lower to upper in the half
missing $i$, removing points of $I$ and
adding points of $J$. All its interior
positions have distance at most $t-1<r$
from the lower end. By the
[cone argument](Outer-Empties.md#a-cone-from-a-mobile-empty)
they are mobile empties on $I$, leaves at
$R$, or clean $R$. The proof there uses
only distance less than $r$ to the current
vertex. If there is no clean $R$, every
change of surplus must mark a departure,
as the old mark in $I$ stays absent.
Thus it could never return to $i$, and
the name cannot change on the same list.
We must meet a clean $R$. Neither endpoint
can neighbor a clean $R$ along this chain,
since the surplus remains off the exchange
and changing the reading as well costs two
extra changes.

For any outer choice containing $i$, remove
$i$ within its pool and take such a chain
through the resulting position as one
endpoint. The clean $R$ is at distance at
most $1+(t-2)<r$ from the given choice.
In particular **no clean pair omitting $R$**
occurs on the outer ranks in this case.

In fact no $M_\zeta$ occurs on either
outer rank when the names differ. Its
omission is on $i$ and is stationary in
the half containing $i$. Its only possible
neighbor of a different state there is
clean $PQ$, just excluded. So this entire
half would have the same $M_\zeta$.

Take one of the interior clean $R$ choices
missing $i$ and insert $i$ in its own
pool, obtaining $y$. Each possible reading
at $y$ has distance at least two from $PQ$.
Indeed the ordinary neighbors give $R,PR,LR$.
With a surplus the reading can also be
empty or a leaf, but not $PQ$ by the
three reading differences. The only
possible omitted triple would be $RPQ$
with an omission on the arrival, impossible
as $i\in I$. Clean triples cannot occur
since the starting singleton is clean.
In particular $y$ has no omission on $i$.

Now compare $y$ with a vertex in the
constant $M_\zeta$ half by changing rank
while keeping $i$ and avoiding any mark
at $y$. This is possible since at least
$r$ points remain available in each pool
after the required moves. The distance
is at most $t-1<r$ and the stationary
omission adds one to the two or more
reading differences, impossible.

## A fixed absent gain

Thus $g(x)\le1$ at every outer choice.
For a half of mobile empties on one outer
rank use the following assignment $b\in RQ$.

* If the opposite is a clean pair take
  the member of $RQ$ outside it.
* Otherwise take the repeated exterior
  gain at the mobile empty.

This is well defined and constant throughout
that half by [one absent gain](Next-Ranks-Surplus.md#one-absent-gain-throughout-the-half).
To detail the transfer, the mobile empty
has excess three from $Y$. At zero every
first exterior cell must hit a difference
to $Y$, forcing the repeated gain to be
$R$ or $Q$ by avoiding the possible loss
row of the surplus and the two common
gain columns. All list errors on either
side are stationary on $i$, and a possible
omission differs from the surplus. These
are exactly the hypotheses of the
constancy argument, applied just within
one rank. At the opposite choice the
name $b$ is absent and is never gained
on the exterior first steps. We have
one constant for each of the two ranks.

## Propagating the assignment Q

Suppose on one outer rank we have $b=Q$.
Every choice there missing $i$ has the
same empty reading with surplus $\eta$.
Its opposite reads one of
$$
                          P,L,R,PR,LR .
$$
Indeed $Q$ is absent, ruling out any
$M_\zeta$. At an opposite singleton the
repeated gain on the empty side is $Q$.
We prove that **this entire description
propagates one rank at a time** to the
other outer rank. This propagation step
does not need the width bound.

Write $y$ for a target missing $i$, and
$x$ for a neighbor on the known rank also
missing $i$, with $y=x-h+l$. Choose $h,l$
avoiding any list errors at $y,-y$. This
is possible by choosing the insertion and
deletion back to the known rank in the
required pools, avoiding $i$ and at most
two further points. More precisely $i$
is absent at $y$ and if it is a candidate
for insertion, there are at least $r+1$
such candidates because the rank decreases
its number of missing $I$ points on that
step. Otherwise each pool in use has at
least $r$ candidates.

At $y$ we have the same empty with surplus
$\eta$ or the leaf $R+\eta$, by the
[row rule](Empty-Rows.md#the-row-rule).
At $-y$ only ordinary states are possible.
Indeed two opposing moving errors at
empty or leaf states would give negative
excess or zero at a wrong offset. A clean
empty or triple requires an error on a
moving point at its neighbor, impossible
at $-x$. A static empty or any error at
$PQ$ or a triple would require the extra
error and at least one reading change,
since $-x$ is in the displayed list. Thus
$-y$ is an ordinary neighbor of $-x$ on
the reading cycle.

We use [protection and the local loss test](Next-Ranks-Winding.md#keeping-just-the-losses-fixed)
on the steps to exterior $T=K-u+v$. At
$g\le1$ the differences at the two starts
are protected. If $s+1$ losses on a step
from high to low persist on a common
exterior step and the low side takes a
full exterior step, the reverse internal
gain capacity is violated. Recall also
that at $g=2$ the two exterior steps on
opposite sides in different rows and
columns cannot touch disjoint nonempty
subsets of the distinguishing names,
by [the two comparisons](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).

**First let $-x$ be high**, hence $PR$ or
$LR$. The leaf at $y$ cannot face a pair
containing $R$, by zero at offset one,
or $R$ itself by negative excess. Against
$P$ or $L$ it gives $g(y)=1$. But then
the losses $N_l+R$ from $yK$ to $xK$
would be protected at both vertices,
contrary to one-sided freezing. Thus $y$
is the mobile empty. If $-y$ drops $R$
to a singleton, the losses $N_l+R$ from
$-xK$ to $-yK$ are protected at $-xK$
and $N_l$ remains protected at $-yK$.
The local test forces the repeated gain
$R$ at $-yK$, leaving $Q$ at $yK$. If
$-y$ reads $R$, the gain at $yK$ is
already forced to be $Q$ by protection.
An unchanged pair needs no gain test.

**Now let $-x$ be low.** At $xK$ the
exterior steps are full, gaining $Q$
exclusively, and hence at $-xK$ they
are full and avoid $Q$.

If $y$ is the mobile empty, $-y$ cannot
be a pair with $Q$. The losses $N_h+Q$
from $-yK$ to $-xK$ would be protected
at $-yK$ and persist at $-xK$, contrary
to the local test. Against an unchanged
singleton the two full exterior arrays
at $xK,yK$ agree. The internal step
differs just on the moving lists,
protected at both ends, so equality
follows by the step bound and parity.
The repeated gain remains $Q$.

Finally suppose $y$ is the leaf. A
singleton opposite can only be $P$ or
$L$, giving $g(y)=1$. The losses $N_l+R$
from $yK$ to $xK$ are protected at $yK$
and persist at $xK$ outside at most the
common gain column of $R$, impossible.
A pair opposite must exclude $R$ and
hence be $PQ$ or $LQ$, giving $g(y)=2$.
Now the two loss sets
$$
                           N_l+R,\qquad N_h+Q
$$
on the steps to $xK,-xK$ are disjoint
and contained in the distinguishing
names at $yK,-yK$. They persist at the
low ends in the stated columns, all
columns for the second set. Thus by the
local test the exterior steps at the
two high ends must touch these respective
sets, impossible in different rows and
columns. This proves propagation.

## A low choice on the boundary

If $Q$ occurred as an assignment on either
outer rank, propagation gives the same
surplus and the same assignment on both.
Otherwise both assignments are $R$. If
the surplus names differ, all choices
containing $i$ on the two ranks are now
low. Indeed clean pairs omitting $R$
were excluded in this case and $R$ is
absent by the assignment.

Suppose an outer choice $x$ containing $i$
is low. Choose $y=-x-h+i$ on the other
outer rank by taking $h\in I$. Write
$\alpha,\beta$ for the surpluses at
$-x,-y$ respectively. On the step from
$-xK$ to $yK$ the differences are
$$
                    N_h,\quad N_i-\alpha,\quad
                    \text{the reading at }y,
$$
also dropping the omission at $y$ if it
has one. The total is $2s+1$ for $y$
high and $2s$ for $y$ low.

All these differences persist on some
common exterior step. At $-x$ the exterior
steps are full and gain the fixed assignment,
which is outside the differences. Avoid
the possible common gain columns of the
one or two reading names at $y$ and of a
possible omission at $x$. This uses at
most two exclusions, since if $x$ has
an omission it reads $PQ$ and $Q$ is
protected at $-x$, while every pair at
$y$ contains $Q$ in this case. At $y$
the indicated differences are protected
except possibly $\beta$ when $\beta\ne\alpha$.
In that case $y$ is low and its exterior
arrays are full, so avoid the common
loss row of $\beta$ as well.

For $y$ high, the full set of differences
would require identical exterior changes,
impossible by gain capacity. For $y$ low,
the common assignment is gained at $-x$
and never at $y$, so the differences
increase by at least one and stay even,
again impossible. This is the
[exchange across halves](Next-Ranks-Surplus.md#the-exchange-across-halves)
with the extra row avoidance for distinct
surplus names.

## Two different constant pairs

All outer choices containing $i$ are
therefore high. The common assignment
cannot be $Q$, as the upper rank lacks
pairs containing $R$. So both surplus
names are the same $\eta$, the assignment
is $R$, the lower rank containing $i$
reads $PQ$, and the upper one is constant
$PQ$ or $LQ$ by connectedness. If both
read $PQ$ then an exchange inserting $i$
within its pool reverses the two states
at excess one, contrary to the
[exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension).

Thus suppose we have $PQ$ below, $LQ$
above. Consider the **entire band**.
At every interior vertex containing $i$,
the distance of the reading to each
of $PQ,LQ$ plus the number of errors
is at most two. Indeed compare to the
corresponding outer half, changing rank
while retaining $i$ and avoiding any other
mark. The distance is at most $t-1<r$.
The only possibilities are therefore
clean $Q,PQ,LQ,LPQ$ and $LPQ$ with
a moving omission. Here we used the
list of [clean and erroneous states](Band-Switches.md#the-states-if-the-conclusion-fails)
together with empty readings and surplus
leaves.

For choices missing $i$, take increasing
chains through them as before. A clean
$R$ in the interior is impossible by
comparison to the lower $PQ$ half, since
one can insert $i$ on the way down, at
distance at most $t-1$. So the fixed
surplus $\eta$ persists on every chain,
leaving only the mobile empty and the
leaf $R+\eta$.

An omission at $LPQ$ in the half containing
$i$ must be on $i$. Otherwise remove $i$
within its pool. The step has at least
three reading differences and only the
one list saving on $\eta$, impossible.
A clean $LPQ$ cannot occur either, as an
exchange retaining $i$ needs an omission
on its arrival by the gain capacity.
Finally an omitted $LPQ$ cannot neighbor
any of $Q,PQ,LQ$ within the half containing
$i$, by the stationary omission. The
half is connected and meets the outer
ranks, so only $Q,PQ,LQ$ occur. It follows
that some choice $x$ containing $i$ reads
$Q$, since the two clean pairs cannot be
adjacent.

### Excluding the intervening singleton

Take $y=-x-h+i$ with $h\in I$ so the
rank of $-x$ is unchanged. If $-x$ is
a leaf, $y$ must also read $Q$, since
a leaf at $R$ has three reading differences
from either pair and only one list saving.
If $-y$ too is a leaf, the losses $N_h+R$
on $-yK\to xK$ are protected at both
vertices since both opposite excesses
are one. This contradicts one-sided
freezing. Thus by interchanging $x,y$
if needed, assume $-x$ is the mobile empty.

Now $g(x)=0$, and the repeated gain at
$-x$ is $R$, since the protected $Q$ is
the only other candidate by the excess
three from $Y$. If $-y$ is empty, apply
the [preceding exchange](#a-low-choice-on-the-boundary)
directly. The same fixed gain is used
at $-y$ when $y$ is low, and for $y$
high all the losses on $yK\to -xK$
are protected at $yK$.

If $-y$ is a leaf and $y$ reads $Q$,
the losses $N_h+R$ from $-yK$ to $xK$
are protected at $-yK$ and persist at
$xK$ by exclusivity of $R$ at $-xK$,
contrary to the local loss test. Finally
if $-y$ is a leaf and $y$ reads a pair
$B$, then $g(y)=2$. The losses from
$yK,-yK$ to $-xK,xK$ are respectively
$$
                        (N_i-\eta)+B,\qquad N_h+R .
$$
They lie in the distinguishing set at
$yK,-yK$ and are disjoint. They persist
at the low ends on all cells except at
most the common gain column of the member
of $B$ other than $Q$. Thus the two
comparisons again give an impossibility
by choosing cells in different rows
and columns. This excludes the intervening
singleton and proves the result.
