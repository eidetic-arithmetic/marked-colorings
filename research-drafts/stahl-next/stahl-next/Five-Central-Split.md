# Full loss rows cannot span the central ranks

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Central columns](Five-Central-Columns.md#setting-and-result) ·
[Earlier propagation](Last-Five-Bound.md#the-two-propagation-tests)

## Result

Let $r,q,t$ be the first three-, four- and five-unit
distances, $m=n-t$, $p=\lfloor t/2\rfloor$. In the
[actual marked setting](Opposite-Slices.md#two-distances)
suppose
$$
              t\ge100000,\qquad m+1<r,\qquad m\le2p/3,
                          \qquad t-p<q .
$$
Then **every shortest five-unit interval has a short
common loss row** when oriented with the two high starts
$X,Z$. This holds for every complementary monotone extension.
In particular the result does not require any repetition
among the first gains.

Suppose all loss rows are full. Use the
[central readings](Five-Central-Columns.md#the-central-readings)
and [regular values](Five-Central-Columns.md#ordinary-representatives-and-distance)
throughout. Take the family of **all** arrival sets $T$
of size $p$ or $t-p$. It is connected by exchanges, allowing
an insertion or deletion when $t$ is odd. The family is
closed under $T\mapsto\bar T=J-T$.

Call a vertex $x=ST$ paired if $x,-x$ are both regular.
This holds except on a fraction at most $40/t^2$ of
$S$ for each $T$. Write $h_x$ for the index of $H_x$ on
the following path numbered from zero.
$$
                         LR,\quad R,\quad RP,\quad P .          \tag{1}
$$
The distance between readings equals the difference of
indices in absolute value. A $C_+$ occurs only at 1
and a $C_-$ only at 2.

Here are the distance rules we use.

* The excess between $x,-x$, or between a neighbor of
  $x$ and $-x$ in the internal choices, is at least one.
  This follows by complementation at distance $m$ or
  $m+1$, below $r$.
* The contribution to excess from $H$ and the errors on
  $I$ is the distance in (1), plus one for each differing
  error on a stationary point and minus one for each
  differing error on a moving point.
* For compatible regular values the $B$ contribution to
  excess is nonpositive, by the
  [metric bound](Five-Central-Columns.md#ordinary-representatives-and-distance).
  In detail the bound on Hamming distance between
  $B(T)$ and $B(T')$ is $s|T\triangle T'|$. In particular
  this is $st$ for $T'=\bar T$, and $st-2s$ or $st-s$
  if $T'$ differs from $\bar T$ by an exchange or a
  single insertion or deletion.

## Interpolating incompatible choices

We claim that **any** regular values at $T,\bar T$ have
distance at most $st$. An exception would require two
opposite prescriptions at the same determining index $i$.
Write $B_b(T)$ for the regular value when membership of
$i$ in the retained set is $b$. Renaming the ends, suppose
$$
                |B_0(T)\triangle B_1(\bar T)|>st .
$$
For any central $T'$ we have
$$
           |T\triangle T'|+|T'\triangle\bar T|=t .
$$
A value at $T'$ compatible with both ends would give the
forbidden upper bound by the triangle inequality. So **every**
central $T'$ has the same determining index $i$.

The distance assumed above is at least $st+2$ by parity.
Switching the bit at either end changes just two names.
Hence for **each** $b$ the distance from $B_b(T)$ to
$B_b(\bar T)$ is exactly $st$, using compatibility for
the upper bound. Take a shortest sequence of exchanges
from $T$ to $\bar T$ with a single insertion or deletion
if needed. The sum of the symmetric differences is $t$.
Every step of size $d$ in symmetric difference therefore
changes exactly $sd$ names in $B_b$, for both bits.

Follow the sequence at either fixed bit. Keep the retained
set fixed except at a rank change, where one point other
than $i$ moves. This uses $2s$ names on every step between
the moving lists and the changes of $B_b$. At most one
further change is possible. For bit zero the only options
are $C_+$ on $i$ and clean $RP$, for bit one they are
$C_-$ on $i$ and clean $R$, by the
[three patterns](Five-Central-Columns.md#ordinary-representatives-and-distance).
Switching between the options at a fixed bit would cost
two, one error and one reading change. Changing the
erroneous name would also cost two.

Choose a bit marked at $T$. At $\bar T$ the same bit
therefore has the same mark, erroneous name and reading.
These data are fixed throughout each respective half.
Compare a vertex at $T$ with the vertex obtained from
its opposite by one retained-set exchange that restores
the chosen bit. The two identical errors on the stationary
point cost nothing and their readings agree. The $B$
distance is $st$, giving excess zero at distance $t-1$.
This contradicts the distance rules and proves the claim.

## A pair with matching errors

Suppose $x$ is $C_+$ on $i$ and $-x$ is $C_-$ on the
same point, with both vertices regular. By interpolation
their $B$ distance is at most $st$, even if the values
are incompatible. Positive excess forces their erroneous
names to agree and the $B$ distance to be exactly $st$.
Call this configuration a match.

We will show there is no match. Start with a match at
$T$, on a missing point $i$ of $S$.

### Moving inside the retained sets

Move to an $I$ neighbor $y$ keeping $i$ missing.
Both $B$ sets on the two sides stay unchanged and both
new vertices are regular by stationarity of the
previous marks. The alternatives at $y$ are

* $C_+$ with the same error or with a new surplus on
  the departure,
* clean $R$,
* $C_-$ with an omission on the arrival.

Indeed if the old error persists the type is fixed.
Otherwise its correction costs one and a new moving
error can save at most one. A new stationary error
would cost a second unit.

The second and third options give excess at most zero
against $-x$. For clean $R$ the reading distance one
is canceled by the old error on a moving point.
For $C_-$ the reading distance is zero, the old error
saves one and the arrival error adds one. Use the
reversed argument for $-y$ against $x$. Thus $y,-y$
are again a match, since the two new marks can
only remain at $i$ or both move to the new departure
as viewed from $x$. More explicitly even if the two
marks were at different points their two errors would
both save a change between $y,-y$, which is impossible.

It follows that **all** $S$ missing $i$ give a match
with the same orientation, $C_+$ on the $T$ side.
Indeed take a shortest path keeping $i$ missing.
A mark on any new departure stays off the remaining
moves until it is replaced, so the argument repeats.

### Transport across the other pool

Take a path of central sets from $T$ to $\bar T$ by
exchanges and, if necessary, one insertion or deletion.
Use at most $t+1$ vertices, replacing the points
in any order.
Use the same retained set except at the rank change,
where one point of $I$ moves.

We first consider any step $x\to y$ along this path,
with both ends paired and with a match at $x,-x$.
Suppose the step keeps the matched point $i$ stationary,
and $x$ has the surplus on this point.
Write $d=|T_x\triangle T_y|$, equal to two or one,
where $T_x,T_y$ denote the arrival sets. We claim
$$
                   |B_x\triangle B_y|\ge sd .                 \tag{2}
$$
If $B_y,B_{-x}$ are compatible, this follows from the
triangle inequality since the other two distances are
$st$ and at most $s(t-d)$.

If incompatible, $B_{-x}$ and $B_y$ must both be
determined by the same index. By the
[three patterns](Five-Central-Columns.md#ordinary-representatives-and-distance)
the index must be $i$ because $-x$ is marked there.
Take instead the vertex $w$ at the arrivals of $-x$,
removing $i$ from its retained set and inserting one
other point. It is $C_+$ on $i$ or clean $RP$ by the
patterns. Compared to $x$, the reading and the two
possible errors together contribute at most two to
the excess. Thus $|B_x\triangle B_w|\ge st$, by
positive excess and parity. The compatibility of
$B_w,B_y$ now proves (2).

For compatible $B_y,B_{-x}$ the same three possibilities
and two exclusions from the preceding subsection apply.
In fact (2) leaves at most one change beyond the $I$
baseline and $B$ cost, and the comparison to $-x$ has
nonpositive $B$ contribution to excess. On a step entirely
inside $J$ no new mark can move. In the incompatible case
$y$ is $C_+$ marked at $i$ or clean $RP$. Clean $RP$
would require correcting the surplus and changing the
reading, forbidden by (2). Thus in either case $y$ is
$C_+$. By reversal $-y$ is $C_-$ and again we have a match.
The mark stays fixed except possibly on an $I$ departure
from the surplus side. If the orientation is followed
from $C_-$ instead, interchange the sides.

### Two halves give a contradiction

Consequently almost every retained set at $\bar T$
missing $i$ gives a match with surplus on the $\bar T$
side. Here and below the fraction of exceptions to
this assertion is less than $1/100$. To see it, choose a
uniform initial retained set missing $i$. If a rank
change is needed, choose the point moved in $I$ uniformly
among eligible points other than $i$. This keeps the
retained set uniform conditional on missing $i$. The
chance that any vertex is not paired is at most
$3(t+1)40/t^2$. At the rank change we must also avoid
the current matched point, which need not yet be known
to be $i$ for an arbitrary initial choice in this half.
This costs at most $1/(p-1)$ by conditioning on the
choice before the rank change. The sum is less than
$1/100$. There is no further $I$ move after the possible
change of mark at that step, so the transport argument
applies.

In the original half at $T$ no match could have moved
its mark to a different point $h$. Otherwise the whole
half at $T$ missing $h$ also gives matches with surplus
on the $T$ side. Taking opposites would put omissions
at $\bar T$ throughout the half containing $h$.
This contradicts the preceding conclusion since among
retained sets missing $i$ more than $1/3$ contain $h$.
Thus throughout the original half the erroneous name
is fixed, by the one-step comparison on stationary
marks.

Also a transported match at $\bar T$ cannot have a
different mark $h$, since the whole half at $\bar T$
missing $h$ would then have surplus there, including
choices containing $i$ whose opposites were already
surpluses. Hence some match at $\bar T$ has this same
mark $i$ and the same erroneous name. The same half
argument, now at $\bar T$, fixes it on the entire
half missing $i$.

Finally compare $x$ with the neighbor of $-x$ formed
by removing $i$ and inserting any other point of $I$.
Both are $C_+$ with the same error, so the readings
and errors contribute nothing to excess. The $B$
values are compatible, since any determining index
of either one must be its marked point $i$, absent
on both sides. This contradicts positive excess and
excludes every match.

## An order on the two sides

At most one of the two arrival sets $T,\bar T$ has
a determining index. Indeed if both have one, choose
opposite retained sets placing the two vertices in
their marked halves. With different indices this can
be done independently. If the two marks have the
same sign, both readings agree, and if the signs
differ the reading distance is one but the marks on
different points cost two below baseline. Both cases
contradict positive excess, by the bound on every
opposite $B$ distance.

For a common determining index, if we can choose a
surplus at one side and an omission at the other, we
obtain the match just excluded. The only remaining
patterns are both of the second kind in
[the table](Five-Central-Columns.md#ordinary-representatives-and-distance)
or both of the third. Choose nearly opposite retained
sets with $i$ present on both sides for the second
kind, absent on both sides for the third. This requires
a single exchange from one opposite. The two clean
readings agree and the two $B$ values are compatible,
again impossible.

Thus at every paired vertex the two $B$ values are
compatible. Their distance is at most $st$ and has
its parity. The errors can only reduce the opposite
distance. Therefore
$$
        h_x\ne h_{-x},\qquad
         |B_x\triangle B_{-x}|\in\{st,st-2\}.
$$
The smaller distance requires the two clean extreme
readings and rules out a determining index on either
side. The larger distance is forced whenever a mark
occurs. If one side has a surplus its opposite must
be clean $P$. Indeed to offset a single error we
need a reading distance at least two, and two errors
would require a match or a distance at least three.
Similarly the opposite of an omission must be clean
$LR$.

Order the two sides by their indices. On an $I$
exchange between paired choices this order cannot
change. Suppose first a surplus occurs at one of
the four positions involved, say at $x$. Its opposite
is clean $P$, so $x$ is lower. To reverse the order
at the neighbor $y$, the position $-y$ adjacent to
$-x$ cannot be clean $LR$ or clean $R$, since those
would take three or two changes beyond the $I$ lists.
If $-y$ is $C_+$, its opposite $y$ must be clean
$P$. If $-y$ has index at least two, again $y$ must
be clean $P$. Comparing $y$ with $-x$ gives a
contradiction. The two clean extreme readings agree
and neither side has a determining index, so the
$B$ contribution to excess is nonpositive.
The case of a marked omission follows by the reversal
interchanging the high starts and complementing the
choices. This reversal sends the index $h$ to $3-h$.

With no marks both indices move by at most one and
reversal requires interchanging consecutive readings.
Here and throughout, this includes the case where one
index starts higher and ends lower. Equal clean readings
across the step once again violate positive excess,
since the opposing arrival sets have at most one
determining index between them.

## An order on arrivals alone

At each $T$ take the more frequent of the two
orders under a uniform choice of $S$. We use only paired
vertices in counting the two frequencies. The chosen
order holds at paired vertices with probability greater
than $0.99$ among **all** retained sets. To see this,
take two independent uniform retained sets and a
permutation-invariant random shortest path between them.
Each point of the path is uniform conditional on the
length, by symmetry, and there are at most $t+1$ points.
The probability of different paired orders at the ends
is at most $40(t+1)/t^2$ by the preceding section.
As this probability is twice the product of their
frequencies and the sum is at least $1-40/t^2$, the
claim follows. The resulting order reverses on
$T\mapsto\bar T$ by complementation within the
internal pools.

Take a step $T\to T'$ in the connected family of
central sets. Choose the retained sets uniformly, keeping
them identical for an exchange, removing a uniform
retained point at an insertion, or adding a uniform
missing point at a deletion. There are choices giving
paired vertices $x,y$ with the two more frequent orders,
and moving no marked $I$ point on either side.
Indeed both marginals are uniform and the probability
of moving a mark at any of the four positions is at most
$4/p$, by conditioning on the retained set at that end.

Write $d=|T\triangle T'|$. On at least one cross
comparison $x,-y$ or $-x,y$ the $B$ values are compatible,
since each opposite pair has at most one determining
index. Suppose first that both opposite $B$ distances are
$st$. Using the compatible cross comparison, of $B$
distance at most $s(t-d)$, in the two triangle inequalities
gives
$$
       |B_x\triangle B_y|,\quad
       |B_{-x}\triangle B_{-y}|\ \ge sd .
$$
The same holds if only one opposite distance is $st$.
Indeed then the other pair has no determining index,
so both cross comparisons are compatible and we can
use the same opposite distance twice.

Thus in these cases each index moves by at most one,
since any error changes on the two steps cost extra.
A reversal would have to exchange consecutive readings.
All four are then clean by the requirements for the
opposite of a mark. The two equal readings on the
compatible cross comparison contradict positive excess.
Finally if both opposite distances are $st-2$, a reversal
would exchange two clean extremes. This is excluded by
the identical cross comparison.

The order is therefore constant on the connected family
and reverses under its complement, a contradiction.
This excludes full common loss rows.
