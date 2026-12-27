# A moving surplus reaches an outer rank below three times the first threshold

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Empty rows](Empty-Rows.md) ·
[Star cuts](Star-Cuts.md)

## Result

Take the [setting of empty rows](Empty-Rows.md#result).
Suppose
$$
                         t=q-2r<r .
$$
Then **at least one outer rank has a mobile
empty reading**. Here $t\ge3$ by
[three ranks](Three-Ranks-Winding.md#result).
We use the same notation as in empty rows
and [band switches](Band-Switches.md#the-states-if-the-conclusion-fails).

## A cone from a mobile empty

Suppose $x$ has an empty reading with surplus
$\eta\in N_i$ at a missing $i\in I$. Take
steps increasing rank, all the way to the
upper rank. No point moves twice and $i$
remains absent. At each vertex we have only

* a mobile empty on $I$,
* a leaf at $R$,
* clean $R$.

Indeed from a mobile empty this follows by
the [row rule](Empty-Rows.md#the-row-rule).
From a leaf at $R$ the mark cannot move.
If it persists, reading $PQ$ would require
three additional changes. If it is corrected,
the step bound allows clean $R$ or a new
error on a moving list with a reading at
distance at most one from $R$. This gives
only the stated cases, since a surplus
must be on the departure.

From clean $R$ the only possible additions
to the list are a clean pair containing $R$
and $RPQ$ with an omission on the arrival,
by the step bound. But both give excess
at least three relative to the original
$xK$, at distance at most $t<r$. The error
$\eta$ is stationary and the omitted triple
can save just one natural change. This
proves the cone assertion. For a mobile
empty on $J$ reverse the roles and go down
to the lower rank.

## No mobile empty on either boundary

Suppose neither outer rank has a mobile empty.
Nor can a clean empty occur there, since
on a same-rank exchange it would need a
surplus at the neighbor and leaves are
forbidden. A static empty there was already
excluded by the [preliminary list](Next-Ranks-Surplus.md#preliminary-list).

By [empty rows](Empty-Rows.md#result) there
is some mobile empty, say on $I$. The cone
assertion gives an upper clean $R$, which
must be constant on that entire rank. Indeed
it is isolated among the upper states. There
is no pair containing $R$ there, and even
a moving omission at $PQ$ cannot neighbor
$R$.

Every interior vertex can now be compared
with an upper clean $R$ along an increasing
path avoiding its possible mark. Use departures
in $I$ and arrivals in $J$, avoiding the mark
in either pool as there are at least $r$ choices
left over. Thus the reading distance to $R$
plus the number of errors is at most two.
In particular there is no leaf at $L$.
A mobile empty on $J$ would make the lower
rank constant $L$ by the reversed argument,
thus excluding leaves at $R$ as well.

If neither leaf occurred, the mobile empties
would be closed on every step retaining the
absence of their current marks, with a changed
mark only on the departure by the row rule.
They have no opposite pair by negative excess.
The [cube exit test](Next-Ranks-Surplus.md#a-propagation-test-for-marked-choices)
on the [cubes covering the band](Band-Switches.md#the-exceptional-order-cannot-occur)
would therefore give a whole half of the band
of mobile empties, contradicting the outer
ranks. So all mobile empties are on $I$.

There is now no clean empty. Departing in $J$
would require a mobile empty on $J$ or a leaf
at $L$. Also a static empty persists on every
step down the ranks for the same reason, which
is impossible. Apply the comparison with upper
$R$ to the lower rank too, using $t<r$.
The only remaining states besides mobile empties
and leaves at $R$ are ordinary clean singletons,
clean $LR,PR$, and possibly clean $RPQ$. A
clean triple needs an omission at its neighbors
by the gain bound, and none are possible.
Moreover clean $Q$ cannot occur. From it
every same-rank exchange within $J$ or step
downward still reads $Q$, since a move to
a mobile empty or leaf requires its surplus
on the departing list. Thus the lower rank
would have a clean $Q$, hence be constant
$Q$ by isolation. But starting at a mobile
empty on $I$, go down to the lower rank
keeping its mark absent. The cone proof works
in this direction now too. No new mark can
appear on $J$, and the comparison with the
starting empty forbids a clean pair. More
explicitly as long as a surplus persists it
is on the original mark, and a clean $R$
may acquire a stationary surplus on another
$I$ point only after that first correction.
In that event an insertion of this new mark
might change the reading. To avoid it, at
each step choose an arrival avoiding both
the original and the current mark. This is
possible since $r\ge3$. We reach a clean
$R$ below, a contradiction to a constant $Q$.

## Two errors leave no space for one further gain

At a mobile empty $x$ with surplus $\eta$
on $i\in I$, the opposite $-x$ cannot read
clean $R$. Suppose it does. Then
$g(x)=E(xK,-xK)=0$, with distinguishing
set $(U-\eta)+R$. The [exterior steps](Central-Orientation.md#opposite-choices)
are full and have common disjoint lists
$D_u,G_v$ and two distinct repeated gains.
At $xK$ the repeated gain must be $Q$.
Indeed its excess to $Y$ is three. An
exterior step must hit a difference to $Y$,
since the new distance is below $q$.
The only unprotected differences are $Q$
and $\eta$, the latter a possible loss,
so one can avoid its row and the possible
common column of $Q$.

By the descending cone just used there
is a lower clean $R$ at $z$ with $i$
still absent. Its opposite is upper $R$.
Here the [matching exterior arrays](Matched-Exterior.md#result)
are full, with repeated gains $L,P$ in
some order. Compare $xK,zK$ on a common
exterior step to $xT,zT$.

* The internal moving lists of the comparison
  are protected on both sides since $i$
  did not move.
* The additional two differences $\eta,R$
  persist on avoiding the possible loss row
  of $\eta$ at $x$ and of $R$ at $z$.
* Avoid also the possible common gain column
  of $Q$ at $z$. Then $Q$ is an additional
  difference on this step.

These choices are possible since $r\ge3$.
They give excess at least three between
$xT,zT$ at distance at most $t<r$, impossible.

## A cut on the five remaining coordinates

Order the readings by
$$
                          P,\ PR,\ R,\ LR,\ L ,
$$
putting the mobile empties and leaves also
at coordinate $R$. A tie of opposite
coordinates can now occur only at matching
clean singletons, by the preceding section
and the negative excess or
[wrong offset at zero](Low-Exterior-Zero.md#result)
for the other ties. At a matching singleton
put first the side whose exterior gain gives
the preceding neighbor on the reading cycle
in the displayed direction. Explicitly take
$Q$ at $P$, $P$ at $R$ and $R$ at $L$.
Here $PQ$ lies just before the displayed path
and $LQ$ just after it.
At each position record which side comes
first in the resulting order. Mark switches
where this choice changes sides. These are
the switches of a binary coloring taking
opposite values at opposites.

There is no switch on an edge with all
four states ordinary. Their increments
in the order above are zero or one in
magnitude. A tie is governed by the
[ordinary orientation lemma](Singleton-Winding.md#the-orientation-lemma),
and a strict reversal interchanging neighboring
readings is excluded by the [exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension).

Now take a position with a surplus, say
on the first side. The second side is
ordinary and its coordinate is different
from $R$. A step avoiding the mark keeps
the first coordinate $R$, by the row rule
and the leaf test. The other side can
neither cross nor reach this coordinate.
Indeed reaching it would require a clean
tie. The only possible move to clean $R$
on the first side is from a leaf, and the
other side at the leaf cannot read $PR$
or $LR$, since that would give zero excess
at offset one. So the second side cannot
neighbor clean $R$ in this case.

Thus every switch has an endpoint all of
whose switches move one particular point.
There are none within the lower rank,
where all states on both sides are ordinary.
This contradicts [star transport](Star-Cuts.md#transport-on-a-band)
by taking the two colors as opposite unit
vectors and using the switches just defined.
The result follows.
