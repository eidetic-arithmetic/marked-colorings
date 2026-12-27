# Every full four-unit band contains an empty reading

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Band switches](Band-Switches.md) ·
[Lists at a step](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
take a minimizing extension with $q+r=n$. At
**every** shortest four-unit interval with
full lists oriented with offsets one, the
central band at $K$ contains an empty reading.

We retain the notation of
[band switches](Band-Switches.md#the-states-if-the-conclusion-fails)
and suppose there are no empty readings.
The list there now needs just two further
states, called leaves in this proof,
$$
             R+\eta,\quad \eta\in N_i,\ i\in I\setminus x,
       \qquad
             L+\eta,\quad \eta\in N_i,\ i\in J\setminus x .
$$
The absent point $i$ is the mark. These
leaves have offset one and do not occur
on either outer rank. We will give them
the same circle coordinates as the clean
singletons $R,L$. We first control the
possible jumps on their edges.

## One whole row of leaves

Take $x$ reading $R+\eta$ as displayed.
On a move keeping $i$ absent it can only
read clean $R$ or another leaf at $R$.
Indeed correcting $\eta$ spends the one
extra change. With a new error on a moving
list the reading could change by one bit,
but the allowable erroneous readings with
no empty reading give no such option.
Keeping $\eta$ requires the same leaf.

On an exchange $x-h+i$ inserting $i$,
the possible targets are as follows.

* Clean $R,L,P,Q,LR,PR$.
* A leaf at $R$, or one at $L$ with
  surplus on $N_h$.
* $M_\zeta$ with $\zeta\in N_i-\eta$.

For the list use the bound $2s+1$ on
changes. Clean readings can differ from
$R$ in at most two bits. With another
error, three bits require both errors
to save changes. At $PQ$ this needs
the indicated omission, since a surplus
on $N_h$ would give offset two at the
end of a full step from offset one.
At $RPQ$ an omitted triple would need
its omission on the arrival to save
enough and that arrival is in the wrong
pool. A clean triple with two reading
differences would also give offset two
on a full step. This proves the list.

Suppose some insertion $y=x-h+i$ gives
a clean singleton other than $R$ or gives
$M_\zeta$. The losses are $N_h+R$. Thus
every alternative arrival $l\ne i$ on
this row staying in the band gives
$$
                    x-h+l\ \text{ reading }\ R+\eta.        \tag{1}
$$
Indeed its losses are contained in $N_h+R$
by [the common lower palette](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
It retains $\eta$ by this inclusion.

In fact a leaf at $L$ cannot be reached.
For such a target with surplus $\zeta$
on $N_h$, the losses include $R$. On an
alternative arrival $l\ne i$, a clean $R$
would lose $N_h+\eta$, already using the
whole capacity without $R$. A changed
surplus at $R$ must be on $N_h$ by the
step bound and is impossible since $h\in J$.
So (1) holds again. But this alternative
neighbor could not neighbor $y$. The two
reading differences and the stationary
$\zeta$ cost three extra changes, while
only $\eta$ can save one.

## Descending to the boundary

Neither clean $Q$ nor $M_\zeta$ can be
reached. Suppose first that $y=x-h+i$
reads $Q$. The gain set on this insertion
is $(N_i-\eta)+Q$. Thus on **every**
insertion $x-h'+i$ with $h'\in x\cap J$
the new state is $Q$. Indeed neither
$L$ nor $P$ can be gained, and clean $R$
cannot neighbor $Q$. A leaf at $R$ would
have to mark $h'$ on the edge from $y$
when $h'\ne h$, impossible in $J$.

If $y$ reads $M_\zeta$, all such insertions
give $M_\zeta$ instead. The gains at $y$
are $(N_i-\eta-\zeta)+P+Q$ so the gain
capacity at arrival $i$ forbids gaining
$\zeta$ anywhere. In both arguments every
insertion in question lies in the band
since the initial leaf has interior rank.

Pick $h'\in x\cap J$ and a missing $l\in I$
different from $i$. Then $x'=x-h'+l$ has
rank one lower. By (1) it has the very
same leaf and the same forbidden target
is reached by $x'-l+i$. This repeats
to the lower rank, impossible.

Consequently, from $R+\eta$ the only
targets with a different circle coordinate
are the **clean** $L,P,LR,PR$ and each
requires inserting $i$. Use the reversed
conclusions for a leaf at $L$. In particular
a leaf at $L$ cannot neighbor clean $P$.

## Propagation starting on an outer rank

The [opposition rules for central states](Band-Switches.md#opposite-central-states)
continue to exclude any two central states
opposite each other, and $D_c$ opposite
a central state other than $H$. In those
arguments no leaf can neighbor $D_c$ or
$H$, so none of the tests change. The
additional possibility for an opposite
to a central state is a leaf.

Use the two [special types](Band-Switches.md#the-exceptional-order-cannot-occur)
with mark $i\in J$, namely $M_\eta$
opposite $P$ with exterior gains $(R,\eta)$,
or $RPQ-\eta$ opposite $P$.

We claim **there is no special choice on
an outer rank**. First observe the following
local rule at a special $x$. Suppose that
for every $l\in I\setminus x$, some
$k\in I\cap x$ gives $-(x-k+l)$ reading
$P$, or at least not a leaf. Then every
neighbor retaining $i$ is special with
omission unchanged or on the arrival.

Indeed for $y=x-h+l$ retaining $i$, the
opposite $-y$ neighbors $P$ at $-x$. A
leaf there can only be at $R$, with mark
$l\in I$. But the step from $-y$ to $-x$
inserting $l$ then has the whole row (1).
In particular $-y-h+k=-(x-k+l)$ is also
a leaf for the stated $k$ if $k\ne h$,
a contradiction, and $k=h$ already excludes
the leaf. Thus no opposite on such moves
is a leaf. Nor can $y$ itself be a leaf,
since from either special type a move
retaining $i$ cannot reach one by the
step bound. The [propagation argument](Band-Switches.md#the-exceptional-order-cannot-occur)
now applies. Its auxiliary choice
$w=x-h+k'$ in ruling out offset two is
itself a neighbor retaining $i$, so the
same checks cover it.

Suppose some choice is special on one
outer rank. At that rank the local rule
holds automatically, since the opposite
after any same-pool move is outer too.
In particular all choices on that rank
with the same selected subset of $J$
are special, by connectivity of the
$I$ choices with $J$ fixed. The mark and
omission on this family are fixed, since
a changed mark would have to be at the
arrival in $I$.

Here is propagation from any such entire
family. For a subset $S\subseteq J$ with
$r\le |S|\le q-r$, suppose every $x$
with $x\cap J=S$ is special. Then all
have the local rule, since the alternative
$I$ exchange is in the same family. They
again have one common mark $i_S\in S$.
Whenever $S'$ is obtained by one insertion,
deletion or replacement retaining $i_S$,
the whole family for $S'$ is special,
provided the rank remains in the band.
Indeed any target in it is reached by
such a step from some member of the old
family, choosing the exchanged $I$ point
as needed.

Take the union of all entire special
families. It has no opposite pair and
is closed under all exchanges retaining
the current mark, with a changed mark
only on the arrival. The [cube exit test](Next-Ranks-Surplus.md#a-propagation-test-for-marked-choices)
on the [cubes covering the band](Band-Switches.md#the-exceptional-order-cannot-occur)
therefore gives the same special omission
throughout a half, and $P$ on its opposite.
This is excluded by the
[same-rank exchange on the boundary](Three-Ranks-Winding.md#no-special-vertex).
This proves the claim, also for the reversed
types by symmetry.

## Switches at a leaf

Apply the [circle construction](Band-Switches.md#the-circle-and-the-switches)
with the indicated additional coordinates.
A leaf cannot have the same coordinate
as its opposite. Against a clean copy of
its singleton the excess would be negative,
and two opposite leaves give negative excess
or zero at offset one. Thus the tie and
static rules are unchanged. On a triangle
with a leaf at $R$, the coordinates are
in the arc from $L$ to $P$ through $R$.
The two extremes cannot both occur since
the targets $L,P$ would be clean and are
not adjacent. Hence the span is at most
three, and likewise for a leaf at $L$.
All triangle and opposition checks for
the circle construction follow.

Every switch incident at a position with
a leaf on either side must move **that
leaf's mark**. Say the first side reads
$R+\eta$ at $x$. If the mark is avoided,
the first coordinate stays $R$ at $y$.
The second coordinate cannot reach $R$.
Otherwise both new states would be clean
$R$. At $-x$ an ordinary neighbor of $R$
would have to be $R,LR,PR$, all impossible
opposite this leaf by negative excess or
zero at offset one. The only other possible
neighbor besides a leaf is $RPQ$ with a
moving omission. Its mark lies in $J$ and
the leaf's in $I$, giving zero at offset
one again.

Nor can the second coordinate cross $R$
in its shorter increment without reaching
it. Ordinary increments have size at most
one, a jump to or from coordinate zero
uses length at most three, and the new
jumps of length two have $R$ only as a
possible endpoint. Thus the midpoint
discrepancy is zero. This proves the
mark assertion for the leaf.

On edges with neither end involving leaves
the [remaining switch tests](Band-Switches.md#where-a-switch-can-occur)
apply. To check the star condition at an
endpoint having a moving omission or exceptional
state opposite an ordinary reading, consider
also incident edges to a leaf. The central
state cannot move to a leaf on avoiding
its mark. As before its coordinate then
stays zero. The opposite coordinate,
if nonzero at the new end, cannot cross
zero since moves among ordinary readings
and leaves avoid zero unless they end there.
If the new pair has both coordinates zero,
there is no switch by the static rule.
This verifies condition 2 of
[transport on a band](Star-Cuts.md#transport-on-a-band).

On the outer ranks we have no leaves,
and the special gain orders have just
been excluded there. Thus the
[lower-rank calculation](Band-Switches.md#the-lower-rank)
applies, verifying condition 3. The
contradiction to transport proves the result.
