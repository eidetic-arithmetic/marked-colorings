# The four-unit threshold is at most half the dimension at the last five-unit distance

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Four directions](Five-Directions.md#result) ·
[A surplus on a missing point](Outer-Ownership.md#the-distance-between-moving-surpluses)

## Theorem

In a minimizing extension of a saving at demand $1+e(C)$ in
[the actual marked setting](Opposite-Slices.md#two-distances),
let $r,q,t$ be the first distances attaining excess three,
four and five, respectively. Then
$$
                           t=n-2\quad\Longrightarrow\quad 2q\le n .
$$
In particular $q+r=n$ forces $t\le n-3$, since $r<n/2$ and
[the first five units](First-Five-Units.md#result) give $t\le n-2$.

We include $r=3$. Moving the common start on a whole
[family of intervals](Five-Unit-Stars.md#a-star-of-deficient-pairs)
lets us discard one reading before comparing opposites.
This matters precisely when a step across to the opposite
side may give zero excess.

Suppose $t=n-2$ and $2q>n$. We have $n\ge15$ by
[the price through rank thirteen](Fourteen-Signs.md#the-theorem).
Use the [fourteen states](Five-Directions.md#fourteen-states),
taking the narrower band
$$
      b\le p\le t-b,\qquad b=\max(3,t-q+1).
$$
It still has $t-2b\ge1$. Throughout the band the classification
uses $t=n-2$, with no need for $r\ge4$.


## Choosing one point for the entire band

Consider the entire slice $a+x$ where
$x\in\binom{I\cup D}{t+1}$ and $p=|x\cap D|-1$ lies in the
band. For any included $p_0\in D$ use the interval starting
at $Iap_0$. The prediction and the five names agree for all
these choices. In particular every included $B_j$ is complete.

We claim that **all surpluses on missing points of $D$ have
the same mark**, if there are any. Such a surplus on $j$
only occurs with reading $R$ at offset zero. Work first with
$x\cap I$ fixed. On exchanging two points of $D$ keeping
$j$ absent, the surplus persists or moves to the point just
removed, with reading still $R$. Indeed to correct it would
spend one loss above the available $s$ unless a name remains
on the departing list. If it persists the reading is forced.

The move to a different point is impossible. Suppose one
occurs. Complete it to three exchanges inside $D$ on distinct
points, inserting $j$ last. There are at least three points
available on either side. The new mark can only stay on a
departed point or move to another departure. Thus at the two
ends each mark is present as a point of the other set. Both
errors save a change. This gives excess $-2$ at distance
three, [impossible](Five-Unit-Columns.md#result).

So every choice in this fixed part missing $j$ has exactly
the same surplus, by connectivity. Two different marks in
this part would both be required at a choice missing both.

Nor can distinct fixed parts use distinct marks $j,l$.
In the first select $l$ and two other points of $D$, omitting
$j$. In the second select $j$ while omitting all three specified
selections of the first. Both choices extend to the required
sizes since at least three points are selected and three
omitted in each part. Again each mark is present at the other
choice, giving excess $-2$ at distance at least three.

Now take $p_0$ equal to this unique mark, or arbitrary if none
occurs. Restrict to the interval from $Iap_0$. There is no
surplus on $D$. Even clean $R$ is impossible. Its offset $-1$
would require such a surplus on removing one point of
$J=D-p_0$ and adding another.

## Two zero comparisons

Write $K=ap_0$, $V=cd$ and identify a choice $x$ of $t$
points in $I\cup J$ with $xK$, writing $-x$ for internal
complementation. Throughout this band we have
$$
                 E(x,-x)\ge1,\qquad E(x,-y)\ge0
$$
when $x,y$ are adjacent, by complementation and the step bound.
The two comparisons $E(x,-y),E(y,-x)$ **cannot both vanish**.
Indeed if both vanish, the triangle inequality gives
$$
                   1\le E(x,-x)\le E(x,y)+E(y,-x)\le1 ,
$$
and similarly with $x,y$ exchanged. Hence $xy$ is full,
and every changed name distinguishes both $x,-x$ and
$y,-y$. Equivalently it keeps its respective starting values
under the two exterior replacements of $K$ by $V$.
Both paths of length two have excess two, contradicting
[simultaneous freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction).


## The two propagation tests

Let $F$ stand for $Q$ or $W$. The states now consist of
clean $LRF,RF,RPF,PF$, together with $RF+$ with a surplus
at a missing point in $I$ and $RPF-$ with an omission at
a present point in $I$.

First, opposite $RPF-$ and $RF+$ remain impossible.
Suppose they occur at $x,-x$. The two errors must use
the same name $\alpha$ on a point $i\in x$, since
$E(x,-x)\ge1$. On an exchange $x\to y$ keeping $i$
the old omission is stationary. The possibilities at $y$ are

* $RPF-$ with the same omission or one on the arrival,
* clean $RPF$,
* $RF+$ on the departure.

Indeed a stationary new error different from the old
would cost two changes. With a new error on a moving
point the readings can differ by at most one. With
no error they must agree. Upon retaining the original
omission the state list gives no other reading at
distance at most one. Similarly $-y$ may have $RF+$
with the same or a new moving surplus, clean $RF$, or
$RPF-$ with a moving omission.

Among these possibilities the positive excess of $y,-y$
requires different readings
and either two clean states or matching erroneous names.
Two clean states give two zero comparisons across the step.
So does a swap of readings with a new error on the moving
point. On each cross comparison in the swap the stationary
error saves one change and the moving one costs one. This
leaves the original pattern with a common erroneous name.


Now [propagate along shortest paths](Five-Directions.md#propagation-with-the-same-final-letter)
throughout the half containing $i$. A mark on a newly
inserted point cannot be removed on this path. No other
point can become marked since the half containing it
intersects the half missing $i$. Thus both halves have
fixed opposite states with the identical erroneous name.
An exchange inserting $i$ within its pool gives two
zero comparisons, a contradiction.

Second, the [propagation with different final letters](Five-Directions.md#propagation-with-different-final-letters)
excludes adjacent $RPF-$ and $RG+$ with $F\ne G$.
Indeed its proof uses the two capacities and connectivity,
ending in two zero comparisons. Neither test requires
strict positivity across an edge.

## A restriction at a single zero

Suppose $y=x-h+l$, and $x,-y$ are clean with the
same reading $H$. Their excess is zero. The following
restrictions hold on the readings of the other two
vertices $y,-x$.

* At $|H|=2$ they cannot both add the same reading name.
* At $|H|=3$ they cannot both drop the same reading name.

To see this, complement $-y$ in the whole ground. The
result $yV$ is three exchanges from $xK$ with excess
three. Hence $r=3$, so this is a shortest three-unit
interval. Every step along every shortest path is full,
so in particular both $x\to y$ and $-y\to -x$ are
full. These are moves $h\to l$ at the two starts
$xK,(-y)K$. By the [common list bound](Signed-Intervals.md#an-additive-array-of-exterior-distances)
their losses have intersection of size at most $s$,
and so do their gains. In applying that bound the
steps at $(-y)K$ are complements of the last steps
viewed from $yV$.


For $|H|=2$ the starts are low and both targets high.
No high target has an omission. Both gains thus include
the entire list of $l$, leaving no room for another common
name. For $|H|=3$ the targets are low with no surplus,
and both losses include the entire list of $h$.

## The eight readings

Use this matrix of successive quarter turns, in the order
$LRQ,RQ,RPQ,PQ,LRW,RW,RPW,PW$. Index by the readings at
$x$ and $-x$ respectively.

~~~text
-0000000
2-000100
22-31110
221-0100
2232-300
23331-00
223222-0
2222222-
~~~

The [check](last_five.py) uses only these rules, where
$g$ at a vertex counts its errors, zero or one.

1. At opposites require reading distance at least $1+g+g'$.
   Indeed every error saves a change. The only way two
   errors can coincide is on a $+,-$ pair. The same
   final letter was excluded, and different final letters
   already give distance three.
2. On an edge require reading distance at most
   $1-|z+z'-1|+g+g'$ by step capacity. Exclude a $+,-$
   step with different final letters.
3. Across an edge apply the restriction at a single zero
   for either clean match.

Running `python3 -B last_five.py` checks 100 ordered pairs
of opposite states and 636 transitions after passing to
readings. Transposing adds two modulo four and a step
never adds two. As in [the sphere construction](Five-Directions.md#the-sphere-in-the-band),
the directions extend to an odd map of $S^2$ to the
punctured plane, a contradiction.
