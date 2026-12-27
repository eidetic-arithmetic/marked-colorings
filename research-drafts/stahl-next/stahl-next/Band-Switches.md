# Empty readings or surplus leaves in every band

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Three ranks](Three-Ranks-Winding.md) ·
[Star cuts](Star-Cuts.md) ·
[Ordinary readings](Singleton-Winding.md)

## Result

Take any minimizing extension in the
[actual marked setting](Opposite-Slices.md#two-distances)
with $q+r=n$. Use **any** shortest four-unit
interval with all lists full, oriented with
offsets one. In its central band at exterior $K$
there is an empty reading or a reading $L,R$
with a surplus.

The band width $t=q-2r$ is unrestricted. We
have $t\ge3$ by [three ranks](Three-Ranks-Winding.md#result).
The argument will localize possible failures
of the ordinary midpoint rule to exchanges
of particular points. The two outer ranks
then prevent the required switches.

## The states if the conclusion fails

Use the notation of
[three ranks](Three-Ranks-Winding.md#result).
The endpoints are $X=IK,Y=JK$ with readings
$LP,RQ$. The internal choices $x$ are the
$q$-sets in $I\cup J$ at ranks
$r\le p=|x\cap J|\le q-r$, joined by any
exchange within this band. Read $x$ at $xK$,
write $-x$ for its internal complement,
$N_i$ for the natural lists and $U$ for
their union.

Suppose the conclusion fails. By the
[one-error and leaf rules](Static-Exterior.md#result)
and the [other clean vertices](Three-Step-Faces.md#the-other-clean-vertices)
we have the following list.

* Ordinary clean singletons and pairs, in
  cyclic order
  $$
                 PQ,\ Q,\ LQ,\ L,\ LR,\ R,\ PR,\ P .
  $$
* The center $PQ$ with a static omission $D_c$
  or a moving omission $M_\eta$, where
  $\eta\in N_i$ at a present point $i$ called
  the mark.
* Exceptional states. These are $LPQ-\eta$
  with an omission on a present $I$ point,
  $RPQ-\eta$ with an omission on a present
  $J$ point, and all states at offset two,
  namely a clean triple $LPQ,RPQ$ or $PQ$
  with a surplus. Call a point carrying
  a list error at such a state its mark as well.

These rules use only the comparisons within
the band, with both parts of each pool of size
at least $r\ge3$. In particular on avoiding
marks one can take exchanges within a pool.
On the lower outer rank $p=r$ the
[preliminary list](Next-Ranks-Surplus.md#preliminary-list)
restricts the ordinary readings to
$P,Q,L,R,PQ,PR$ and excludes all exceptional
states. The upper outer rank has the reversed
rule. This calculation uses distance $r$ from
one endpoint, the bound three below $q$ and
comparison one step back at distance $r-1$.

Write $H$ for clean $PQ$. Call $H$, the moving
omissions and the exceptional states *central*
in this proof. We reserve the static omissions
$D_c$ for a separate treatment.

## Opposite central states

We show that **opposite a central state
other than $H$ there is always an ordinary
reading different from $H$**. Opposite $H$
there may also be a static omission.

As usual $g(x)=E(xK,-xK)\ge0$ and
[zero requires two offsets zero](Low-Exterior-Zero.md#result).
To calculate $g$, take the Hamming distance of
the readings, add the number of differences
on static names and subtract one for each
list error occurring on just one side. Use
[exterior protection and one-sided freezing](Next-Ranks-Winding.md#keeping-just-the-losses-fixed)
and the [full exterior arrays at zero](Central-Orientation.md#opposite-choices).
Every exterior first step still leaves distance
less than $q$ from both original endpoints,
since $q-r+1<q$.

Thus two copies of $H$ are impossible, as
are $M_\eta$ opposite $H$ or another moving
omission. The [gain comparison](Central-Orientation.md#opposite-choices)
excludes $M_\eta$ opposite $D_c$ and gives
the same table of repeated extras when
it is opposite $P$. In using that comparison
at $r=3$ the unprotected names to be avoided
in common lists are at most two possible
gains and one possible loss for either
endpoint, even if there are three in total.

Two states each having a moving omission
at $PQ$ or at a triple cannot be opposite,
since their marks differ and two reading
differences could give only zero at wrong
offsets. Nor can two exceptional states
be opposite. Indeed take one exchange
within a pool avoiding both possible marks.
At offset two the gain capacity forces an
omission on the arrival. From an omitted
triple retaining its mark the next state
again has a moving omission, unchanged or
on the arrival. Otherwise gaining the old
omission and the whole arriving list would
exceed capacity. The two resulting omissions
are impossible as just seen. Offset two
opposite $M_\eta$ also gives negative excess
or zero at wrong offsets.

We exclude an exceptional state opposite
$D_c$. At an omitted triple, take steps
to an outer rank, each time retaining
the current mark. The next state has a
moving omission. The opposite, neighboring
$D_c$, is either $D_c$ again or central.
Indeed an ordinary reading other than $H$
would require at least two extra changes,
as would a different static omission.
The only possibility is again an omitted
triple opposite $D_c$, since the omitted
triple opposite $H$ gives zero at wrong
offsets. This cannot continue to the outer
rank. At offset two a single exchange avoiding
the possible mark already gives a moving
omission opposite $D_c$ or a central state,
also impossible.

It remains to exclude offset two opposite
$H$. Only a clean triple or static surplus
can give nonnegative excess. Let $b$ be
the extra name, one of $L,R$ or static.
Take $y=x-h+l$ within a pool, with $l\in J$
if $b=L$, $l\in I$ if $b=R$, and either
for a static $b$. Then $y$ has an omission
$\zeta$ on $N_l$ by the gain capacity.
Its reading is contained in the old one,
and the leaf orientation forces $M_\zeta$.
The opposite $-y$ neighbors $H$ and so reads
$P$ or $Q$.

Now the [loss test for offset two](Three-Ranks-Winding.md#opposites-of-exceptional-states)
applies. In detail $g(y)=0$. For $l\in J$
the excess from $Y$ to $yK$ is three, so
the repeated exterior gain at $yK$ must
be $R$ or $\zeta$. Indeed the only other
possible unprotected difference is $P$,
a loss, and we can avoid its row and the
two possible common columns. For $l\in I$
the gain must be $L$ or $\zeta$. Thus the
losses $N_h+b$ on $xK\to yK$ persist on
some exterior step. They are protected at
$xK$ since $g(x)=1$, and $N_h$ is protected
at $yK$ while we can avoid the possible
common column of $b$. This contradicts
the full exterior step at $yK$, which
leaves gain capacity only $s$ there for
the reverse internal step.

## The exceptional order cannot occur

Use exactly the two special types of
[three ranks](Three-Ranks-Winding.md#the-two-states-that-propagate-together).

1. $M_\eta$ opposite $P$ with repeated
   exterior gains $(R,\eta)$ in that order.
2. $RPQ-\eta$ opposite $P$.

The mark $i$ is in $J$ in both cases.
On retaining $i$ every neighbor $y=x-h+l$
is again special, with the omission unchanged
or on the arrival. Here are the details of
the transfer of the propagation proof.

* From type 1 a nonexceptional target can
  only be $H$ or a moving omission, by the
  step bound. The opposite neighbors $P$,
  so by the preceding section it reads $P$
  or $PR$. Thus [the nonexceptional rule](Next-Ranks-Winding.md#the-exceptional-order-of-two-gains)
  applies. For an omitted triple the same
  two opposite readings are possible and
  the [two loss tests](Three-Ranks-Winding.md#from-type-1-to-an-omitted-triple)
  apply without any rank condition.
* From type 1 to offset two the only possible
  target is $PQ$ with surplus on $N_h$.
  It lies strictly inside the band. Hence
  $w=y-l+k$ for $k\in I$ absent at $y$,
  $k\ne h$, is still in the band. This
  gives the [same contradiction](Three-Ranks-Winding.md#from-type-1-to-offset-two)
  via an omission on $N_k$.
* From type 2 the [gain capacity and loss tests](Three-Ranks-Winding.md#from-type-2)
  use only that the new state is $M_\zeta$
  or $RPQ-\zeta$ and the opposite reads $P$
  or $PR$, as before. A change to $LPQ$
  with omission would need the extra gain
  $L$ above capacity even if the omission
  moves to the arrival.

Every edge of the band lies on an antipodal
cube contained in the band. At rank $p$ take
$t$ mixed pairs, $p-r$ of them chosen on $J$
and $q-r-p$ on $I$, and $r$ pairs in each
pool. A specified cross-rank step can be
reserved as one of the mixed pairs, a
same-rank step as a pair in its own pool.
Thus the [cube exit test](Next-Ranks-Surplus.md#a-propagation-test-for-marked-choices)
applies. The half containing $i$ is connected
by exchanges within ranks and moves between
ranks keeping $i$. Special choices have no
opposite pair. So if any exist, the same
omission occurs throughout that half and
the other half reads $P$. On the outer ranks
every special choice has type 1. The
[final same-rank exchange](Three-Ranks-Winding.md#no-special-vertex)
removing $i$ now contradicts the two
prescribed orders of exterior gains.
This also excludes the reversed types under
$(I,L,P)\leftrightarrow(J,R,Q)$.

## The circle and the switches

Identify the plane unit circle with
$\mathbb R/8\mathbb Z$. Give the ordinary
readings the coordinates $0,1,\ldots,7$
in the order displayed above, starting
with $H$. Give **every other state zero**.
Write $h_x$ for the coordinate at $x$.

On any edge take the shorter signed increment
of these coordinates. This is unambiguous
and has magnitude at most three. Indeed
ordinary neighbors differ by at most one,
and no other state can neighbor $LR$.
Even an omitted triple would require three
reading changes with at most one saved
natural change. On every triangle the
coordinates lift to an interval of length
at most three, with these increments.
For a triangle with a nonordinary state,
use $[-3,3]$ and note that the ordinary
coordinates there are mutually equal or
adjacent in that interval.

Set aside vertices $Z$ where both sides
have coordinate zero. By the opposition
rules these are exactly
$$
                    (D_c,H),\ (H,D_c),\ (D_c,D_d)
                    \qquad(c\ne d\text{ in the last case}),
$$
with the equal static pair excluded by
[static exteriors](Static-Exterior.md#result).
Outside $Z$ use the [ordinary midpoint](Singleton-Winding.md#midpoints-on-the-cycle)
with the new coordinates. Namely take
$d_x\in(0,8)$ congruent to $h_x-h_{-x}$
if the coordinates differ. If they agree
they are the same clean singleton. Set
$d_x=0$ when the exterior gain extra at
$xK$ gives its forward neighbor, and $8$
otherwise. Thus $d_{-x}=8-d_x$. Put
$$
                           F(x)=h_{-x}+d_x/2
                           \pmod 8 .
$$
This is odd as a unit vector.

For an edge $x,y$ outside $Z$ write $u,u'$
for the coordinate increments on $x,y$
and $-x,-y$. Mark a switch if
$$
                            d_y-d_x\ne u-u' .
$$
The discrepancy is then $8$ or $-8$ and
the switch is invariant under opposition.
On any triangle outside $Z$ the discrepancies
sum to zero, so its switches are even in
number. After signs are changed across
switches, the vectors have angular increments
$(u+u')/2$ summing to zero. They therefore
lie in an arc of length at most three, in
particular in an open half-plane.

At $Z$ choose distinct unit vectors $v_c$
in an open arc of radius $1/4$ about
coordinate $6$. Give $D_c$ the vector $v_c$
and $H$ the zero vector for this rule only.
Take $F(x)$ to be the vector of its first
state minus that of its second. Declare
no switch on an edge meeting $Z$.

Here is the triangle check. A triangle inside
$Z$ uses at most one static name on each
side. If these two names differ, the vectors
are nonzero nonnegative combinations of
$v_c,-v_d$, as in the [label rule](Star-Cuts.md#a-label-version).
With only one name, its side cannot switch
on an edge by the [exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension)
for $(D_c,H)$ interchanging with $(H,D_c)$.
Now $D_c$ neighbors only states of coordinate
zero. Thus $(D_c,D_d)$ has no neighbor outside
$Z$, and a triangle meeting both regions
has all its $Z$ vertices identical in state,
say $(D_c,H)$ up to reversal. At every other
vertex of that triangle the first coordinate
is zero and the second is $1$ or $-1$ since
it neighbors $H$. The latter is the same
throughout, since $P,Q$ cannot be adjacent.
So no edge of the triangle switches. The
other vectors have coordinate $4.5$ or
$7.5$, in an open half-plane together with
$v_c$. This verifies condition 1 of
[transport on a band](Star-Cuts.md#transport-on-a-band).

## Where a switch can occur

On an edge with all four states ordinary
there is no switch by the midpoint rule.
If a vertex outside $Z$ has first side
$D_c$, its coordinate stays zero at every
neighbor. On the opposite side the coordinate
must remain nonzero for a neighbor outside
$Z$. The two nonzero states are ordinary
and equal or adjacent on the cycle avoiding
zero. Hence no switch occurs on this edge.

Suppose next that the first side has a
moving omission or is exceptional. Its
opposite is ordinary with nonzero coordinate.
Every exchange avoiding its possible mark
leads to a state of coordinate zero on the
first side. Indeed from $M_\eta$ retaining
the mark, any clean target other than $H$
would have to change the reading as well
as correct the omission. The exceptional
states have the stronger omission rule
already proved. Thus again there is no
switch on such an exchange.

It follows that every switch has an endpoint
with a marked point and **every switch at
that endpoint moves that point**. There
cannot be a second such state on the other
side there by the opposition rules. This
is condition 2, since a matching uses the
point only once.

## The lower rank

Finally there is no switch within the lower
rank. Here the two sides are on the two
outer ranks. There are no exceptional states
or $LR$. By the previous section it suffices
to consider an edge incident to $M_\eta$.
Lift both sides to the interval
$$
 \begin{array}{c|rrrrrrr}
       &R&PR&P&H&Q&LQ&L\\\hline
       &-3&-2&-1&0&1&2&3
 \end{array}
$$
with $M_\eta$ at zero. A moving omission
cannot neighbor $L$ or $R$, since the three
reading differences save at most one list
change. These lifts therefore give the
correct increments. A switch would reverse
the order of the two sides in the interval,
with ties broken at a singleton according
to the exterior gain rule.

Starting at $(M_\eta,R)$ the second side can
only stay at $R$ or move to $PR$. The first
cannot reach $R$, nor can both sides read
$PR$. Thus no reversal is possible. The
same holds for $L$. Starting at $(M_\eta,P)$
or $(M_\eta,PR)$ a reversal can only use the
nonpositive part of the interval on both
sides at the new vertex. Indeed the second
side starts negative and cannot pass zero
in one step. Here the priority for the
smaller coordinate is $R$, then $PR$, then
$P$, breaking ties at $P$ in favor of the
side gaining $R$. The first side cannot
reach $R$, so this is exactly the
[two-rank side choice](Next-Ranks-Winding.md#edges-meeting-the-added-pair),
including the [rule without $PR$](Central-Orientation.md#choosing-a-side).
Those edge tests use the exclusion of the
special gain order just proved and at most
two avoided columns. They therefore apply
here and exclude reversal. The positive
part follows by symmetry.

This verifies condition 3. The contradiction
to [transport on a band](Star-Cuts.md#transport-on-a-band)
proves the result.
