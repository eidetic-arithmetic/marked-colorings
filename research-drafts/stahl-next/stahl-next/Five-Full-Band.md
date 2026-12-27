# Full five-unit intervals with room for a central band

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[First five units](First-Five-Units.md#a-zero-on-the-exterior) ·
[The last distance](Last-Five-Bound.md) ·
[Direction and link checks](five_full_band.py)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
let $r,q,t$ be the first distances attaining excess at least
three, four, five respectively. Put
$$
                   m=n-t,\qquad b=\max(m+1,t-q+1).
$$
Suppose
$$
                   2\le m<r,\qquad t\ge 2b+1 .                \tag{1}
$$
Then **no shortest five-unit interval has all its common
lists full**.

In particular this applies to every minimizing extension
with $q+r=n$. Indeed $q<t\le n-2$ by the
[first five units](First-Five-Units.md#result), and
[$q\ge3r+1$](Three-Times-Threshold.md#result) gives
$t\ge2r+1$ while $b\le r$.

We allow errors on **either** side of the point lists.
When two neighboring directions are opposite, we use
the full exchange lists to determine which semicircle
can be used on every triangle through the edge.

## The central band

Assume full lists. Write $X=IK$, $Y=JK$ and $V=(IJK)^c$,
with $|K|=|V|=m$. Equalize to weight $s$, and use
[the endpoint orientation](First-Five-Units.md#a-zero-on-the-exterior)
with $X,Y$ at offsets one and zero. Use disjoint $s$-lists
$N_i$ on the points of $I,J$, actual palettes
$$
  P(X)=U+\sum_{i\in I}N_i+L+R+P,\qquad
  P(Y)=U+\sum_{j\in J}N_j+Q+W .
$$
Here $U$ consists of $sm-1$ common names. From $X$ a first
step exchanges the two relevant lists and loses $L$, from
$Y$ it exchanges them and gains $R$. Indeed each of the
two extra loss names at $X,Y^c$ is independent of the
departure, as two full loss rows at the same start have
symmetric difference at most $2s+1$ and already differ
on two disjoint $s$-lists. These two names differ by
fullness of the common lists. All first changes
distinguish the endpoints.

Identify a $t$-set $x$ of $I\cup J$ with $xK$, and write
$-x$ for its complement in $I\cup J$, still at $K$.
Work in the band
$$
                        b\le p=|x\cap J|\le t-b .
$$
Both distances to the endpoints are below $q$. At least
$m+1$ points of each pool are selected and as many omitted.
Use the [five-name reading](Five-Unit-Errors.md#reading-one-interval)
$H$ on $L,R,P,Q,W$. A point-list name is erroneous if
it disagrees with membership of its point. Count errors
on already moved lists by $u$, on lists still to move by
$v$, on constant names by $w$. With $h=|H\triangle LRP|$,
$$
            e=E(X,x)=h-u+v+w,\qquad
            f=E(Y,x)=5-h+u-v+w .
$$
Thus $w=0$ and $\{e,f\}=\{2,3\}$.

For a first or second step $S$ from $X$ towards $x$, write
$g=E(X,S)$, and let $a$ count changes from $X$ to $S$
undone at $x$. Then
$$
                         e-g+2a=E(S,x)\le3 .
$$
Here $g\ge1$ by comparing to $Y$ at distance below $t$.
At a second step all four point lists and $L$ have changed.
Indeed undoing a change of any first step on the way to
$S$ would give a last step of excess at least $g-1+2>1$.
Consequently $e=3$ forces $u=0$ and $L$ absent, using
first steps. At $e=2$ we have $u\le1$ by covering any
two errors with a second step. If $u=1$ then $L$ is absent
by comparing with a first step covering the error. Use
the reversed rules for $f,v$, with $R$ present in place
of $L$ absent.

Thus at most one error occurs. Call its point the mark.
Use $+,-$ for a surplus on a missing $I$ point or omission
on a present $I$ point, respectively. Use $b',j'$ for
the corresponding errors on $J$. The offset $z$ is
$|H|-2$ plus one for a surplus or minus one for an omission.
On a same-pool step avoiding the mark both losses and gains
are at least $s-1$. The [capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
give $-1\le z\le2$. Listing the options with $F=Q,W$ gives

| Reading | Possible errors |
|:---|:---|
| $R$ | clean, $b'$ |
| $LRF$ | clean |
| $RF$ | clean, $+$, $j'$ |
| $RPF$ | clean, $-$, $b'$ |
| $PF$ | clean |
| $RPQW$ | clean, $j'$ |

## Two exceptional points

For any two vertices of the band compute excess by taking
the reading distance, adding one per error on an unchanged
point and subtracting one per error on a changed point.
An identical erroneous name at both vertices contributes
nothing in total, regardless of its point.

First discard $RFj'$ and $RPFb'$. At the former, exchange
within $J$ keeping the mark. Since $z=-1$, a surplus must
be retained on the departure to lose at most $s-1$.
Nothing in the reading can be lost. Thus the new state
is $RPFb'$ on that departure. Dually from $RPFb'$ keeping
the mark one must reach $RFj'$ on the arrival. Performing
two disjoint exchanges avoiding the original mark in
either order forces different marks at their common end.

There is at most one point $k_b$ anywhere in $J$ carrying
an $Rb'$ surplus in the band. Similarly there is at most
one point $k_j$ for an $RPQWj'$ omission. Here is the
[fixed-part argument](Last-Five-Bound.md#choosing-one-point-for-the-entire-band)
at general $m$.

Fix the $I$ part of a choice with $Rb'$. Exchanging within
$J$ keeping the mark absent, a correction would spend an
extra loss beyond the available $s$, unless a surplus
remains on the departure. Thus the state persists with
the same surplus or one on the departure. In the latter
case complete this step to $m+1$ disjoint exchanges
inserting the initial mark last. The new mark stays or
moves to another departure. At the two ends each mark
is present as a point of the other choice, so excess is
$-2$ at distance $m+1$. This contradicts minimality of
$t$ after complementation. Thus every choice in this
fixed part missing the mark has the same surplus. Two
different marks in this part would both be required
at a choice missing both.

If different fixed parts have different marks, choose
$m+1$ points of $J$ including the second mark and
avoiding the first. Select them all in the first part,
omitting its mark, and omit them all in the second,
selecting the first mark. These choices extend to the
required sizes. Again excess is $-2$ at distance greater
than $m$. The same argument with gains and omissions
proves the other assertion. Clean $R$ is now impossible,
since removing any selected $J$ point and adding another
would require a surplus on the departure. Dually clean
$RPQW$ is impossible.

## Two zero comparisons and a full step

For adjacent $x,y$ in the band,
$$
           E(x,-x)\ge1,\qquad E(x,-y), E(y,-x)\ge0 .        \tag{2}
$$
The complementary distances are $m<r$ and $m+1\le r$,
and excess at distance $r$ is at most three.

Both cross comparisons cannot vanish. Indeed then
$E(x,-x)=E(y,-y)=1$ by the step bound, with both steps
$x\to y$, $-x\to-y$ full. Equality on the paths
$x,y,-x$ and $y,x,-y$ shows that every name of the first
step distinguishes both opposite pairs. Hence it stays
fixed at both sides under the exterior replacements
$K\to V$. The two exterior excesses are two. This
contradicts [simultaneous freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction).

If just $E(x,-y)=0$, both steps are still full by
(2). If $x,-y$ are clean with the same reading, the
[single-zero restriction](Last-Five-Bound.md#a-restriction-at-a-single-zero)
applies with two exceptions.

* At offset zero they cannot both gain the same reading
  name, unless one target has $j'$ on the arrival.
* At offset one they cannot both lose the same reading
  name, unless one target has $b'$ on the departure.

Indeed $xK$ to $yV$ has excess three, so $m+1=r$.
The moves $x\to y$, $-y\to-x$ have the same departure
and arrival. Their loss lists intersect in at most $s$
names, and likewise their gain lists, by the
[common list bound](Signed-Intervals.md#an-additive-array-of-exterior-distances)
on this shortest three-unit interval. At offset zero
both targets are high. Unless the stated exception occurs
the entire arrival list is gained by both, since the only
high state with an omission is $RPQWj'$. Use losses for
the other case.

Exclude also any step exchanging a surplus and an omission
in the same pool with reading distance three. These are
$RPF-,RG+$ with $F\ne G$ or $RPQWj',Rb'$. The two
errors must save changes on different names of the same
moving point $i$, giving a full step. As in
[propagation with different final letters](Five-Directions.md#propagation-with-different-final-letters),
if the step removes $i$, the surplus name is outside
the complete loss list and the omitted name outside
the reverse gain list. Hence **every** such removal
at this start forces that surplus, and every such
insertion at its neighbor forces that omission.
The readings also agree on each collection of neighbors,
since with the same error any two alternatives differ
in two reading names. The graph of exchanges of $i$
is connected by the argument there, interchanging the
pools for $i\in J$. Thus the states, including the names,
are constant on the respective halves. Any exchange of
$i$ gives two zero comparisons, impossible.

## The finite tests

Use [five_full_band.py](five_full_band.py), with $b,j$ for
$b',j'$ in the state strings. Append one bit to each state
saying whether its mark moves in the step. Use zero for
a clean state. On the four states at $x,-x,y,-y$ check
both opposite pairs, both steps and both cross comparisons.

* At opposites require reading distance minus the number
  of errors to be at least one. For opposite error signs
  in one pool with equal movement bits, allow cancellation
  of both penalties.
* On a step add one per stationary error and subtract
  one per moving error. Allow two stationary errors of
  the same type to cancel. Require the result at most
  $1-|z+z'-1|$, using both capacities. Exclude the
  distance-three exchange just proved. Also exclude
  two moving errors of types $+,j'$ or $-,b'$ since
  that requires the same arrival or departure to belong
  to both pools.
* Across a step subtract one per stationary error and
  add one per moving error. Allow cancellation of two
  stationary errors of opposite signs in one pool.
  Require both results nonnegative with at least one
  positive. Apply both clean single-zero tests above.

On the last two tests, cancellation of two moving errors
can only make the inequality harder. Each test can use
its own favorable cancellations.

## Propagating one name past the two exceptional points

We cannot have
$$
                  A=(RPF-,RF+)
$$
at $x,-x$. For otherwise by (2) both errors are the same
name $\alpha$ on some $i\in I\cap x$. For a step keeping
$i$ the finite tests give just five options at $y,-y$.

1. $A$ with both errors stationary.
2. $A$ with both moving.
3. $(RPF,Rb')$ with the error moving.
4. $(RPQWj',RF)$ with the error moving.
5. $(RPQWj',Rb')$ with both moving.

In the first case both errors retain the same name,
since changing it would cost two on the step.
In the second case the new common omission at $y$ is
on an arriving point of $I$. Complete this one step
by $m$ further exchanges within $I$ on distinct points
removing $i$ last. There are enough points even if the
first step removed a point of $J$. Until the last step
the new mark stays or moves to a later arrival, since
the last three options require a $J$ arrival. The same
holds on the last step since $i$ is no longer the current
mark. Both endpoint errors save a change, giving excess
$-2$ at distance $m+1$, impossible.

Only inserting $k_b$ or $k_j$ can now interrupt $A$.
Consequently **every choice containing $i$ and omitting
both exceptional points has $A$ with the original name**.
Follow a shortest path to it in the band, matching
within the pools first, then changing rank monotonically.
No exceptional point is inserted.

If the exceptional points coincide, or there is at most
one, choose $k$ equal to that point or arbitrary in $J$
if none. Take $x$ containing $i$ and omitting $k$, one
rank below the top of the band. Then $y=x-i+k$ and
$x,-y$ both have $A$ with the same name, giving two
zero comparisons.

If the two points are distinct take $x$ containing
$i,k_b$ but omitting $k_j$. Put $y=x-i+l$ with another
$I$ point $l$ outside $x$. Thus $-y$ contains $i,k_j$
but omits $k_b$. Each of $x,-y$ is reached by one
$J$ exchange from a choice omitting both exceptional
points and containing $i$. At $x$ only $A$ or option 3
is possible, at $-y$ only $A$ or option 4. Two $A$'s
again give two zeros. Options 3 and 4 together also
give two zeros, since in each cross comparison the
single reading change is saved by a moving error.
With just option 3 opposite $A$ the step from $Rb'$
to $RPF-$ costs excess $2+1-1=2$ since $k_b$ stays
and $i$ moves. With just option 4 use $RF+$ to $RPQWj'$
and $k_j$ instead. This proves the exclusion.

## Directions and half-turns

Use this direction table in the order
$Rb',LRQ,RQ+,RQ,RPQ-,RPQ,PQ,LRW,RW+,RW,RPW-,RPW,PW,RPQWj'$.
Index by the states at $x,-x$, ignoring movement bits.
The digits are successive positive quarter turns.

~~~text
-0---113---222
2--22123322222
------13-2222-
-0---113332322
-0-----333-33-
33-3--1333233-
3033-3-3332333
1111111--11211
-1-1111-----2-
-0011113---111
-000-003------
00011110-3--2-
0000111303-0-0
00-0--13-3--2-
~~~

Transposing adds two modulo four. Draw a shortest circular
arc along every edge. For opposite directions we must
choose between two semicircles. The checks below ensure
that all three arcs around any triangle lie in a common
closed semicircle and that the construction is odd.

Run `python3 -B five_full_band.py`.
There are 216 initial opposite pairs with movement bits,
208 after discarding $A$ and its reverse, 5,968 ordered
transitions and 60 half-turns. Up to reversing the edge
and taking opposites there are two kinds of half-turn.

### The half-turn with two moving errors in $I$

This is
$$
          (RQ,RPW)\ \longrightarrow\ (RW+,RPQ-),
                  \qquad 3\ \longrightarrow\ 1.
$$
Use the semicircle through 2. Both errors move, so on
$y=x-i+l$ they are both on $i\in I$. Both steps are full.
For any common neighbor $z$ on the side missing $i$,
the step $x\to z$ also removes $i$. The surplus name
at $y$ lies outside the complete loss list, hence persists
at $z$. Similarly $-z$ has the same omission as $-y$ by
the complete gain list at $-x$. Adjacency to $y,-y$
forces the same readings because different readings with
these errors differ in two names.

For a common neighbor $z$ containing $i$, the step from
$y$ adds $i$. Its reading gains are contained in $\{Q\}$
by the full step back to $x$. Similarly the reading losses
from $-y$ to $-z$ are contained in $\{Q\}$. A moving
$I$ omission at $z$ would have to be on $i$, but would
require gaining $P$. A moving $I$ surplus at $-z$ would
require losing $P$. Impose these tests on the transitions
out of $y,-y$, keeping just pairs of states also reachable
from $x,-x$ with some movement bits. The check
`check_i` gives direction 2 or exactly one of the two
endpoint pairs of states. Thus if there is another
half-turn it takes the same route.

### Half-turns at an exceptional point in $J$

The remaining normalized cases all have form
$$
                     (D,H)\ \longrightarrow\ (H,T),
$$
where $D=Rb'$ or $RPQWj'$ with moving mark $k$, and
$H$ is clean. The clean cross comparison is zero, so
both steps are full. There are 18 such ordered cases
before identifying reversals by taking opposites.
If $T\ne D$, use the **positive** semicircle from the
first displayed pair to the second. Extend by reversal
and antipodes. The normalization is unique here.

If $T=D$, the marks at $x,-y$ are both $k$ by uniqueness
in $J$. Their erroneous names differ, since equality
would give the other zero comparison. Order the names
once and take the positive semicircle if the name at $x$
is earlier than that at $-y$, the negative one otherwise.
Changing $x\to y$ to $-y\to-x$ interchanges the two names,
as required for oddness.

Here are all the additional tests in `check_j` for a third
vertex $z$ adjacent to both. In each case retain just
state pairs at $z,-z$ reachable also from $y,-y$ with
some movement bits.

* If $z$ agrees with $x$ on $k$, it has the same
  error as $x$. Indeed for a surplus the name lies
  outside the complete loss list at $y$ on removing
  $k$, and for an omission outside the complete gain
  list on adding $k$. Use a stationary error at both
  $x,z$ on this edge.
* If $z$ agrees with $y$ on $k$, the error moves
  on $x\to z$. For a surplus take reading gains from
  $x$ contained in those to $y$ and reading losses
  from $-x$ contained in those to $-y$, by the two
  complete lists on $k$. For an omission interchange
  losses and gains. If $T=D$, the first test applied
  to $-y,-x$ also forces the same error at $-z$ as
  at $-y$, moving on $-x\to-z$.

At $T=D$ the resulting pairs always agree with the
endpoint on the same side of $k$. In particular all
half-turns in this triangle use the same two erroneous
names in the same order when directed across $k$.
At $T\ne D$ the results are

* the pair at $x$,
* the middle direction on the positive semicircle, or
* a pair giving another normalized positive half-turn
  from the pair at $x$.

Thus these triangles also lie in a common semicircle.

## Filling the triangles

Triangles with no half-turn lie in a quarter circle.
The continuous circular map on the edges therefore extends
over every triangle, by lifting its boundary into a closed
interval of length at most $\pi$ and filling there.
Choose the fillings on opposite triangles by antipodes.

Now use [the sphere in the band](Five-Directions.md#the-sphere-in-the-band).
Its score construction needs only $t-2b\ge1$ and uses
points, edges and triangular faces. We obtain an odd map
of $S^2$ into the circle, impossible by Borsuk–Ulam.
