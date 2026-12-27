# A two-unit deficit with a single shared rare error

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[The private comparisons](Private-Errors.md#the-interval-for-all-good-pairs) ·
[Three units propagate](Saturated-Propagation.md#the-theorem) ·
[Local witnesses](Four-Unit-Copies.md#many-witnesses-of-the-deficit)

## The reduction

Use a sequence of actual marked savings at demand $1+e(S)$
on $KG(2n,n-1)$ with equalized complementary monotone
extensions. Suppose the first distance $t$ of excess
at least five satisfies
$$
                          t/\sqrt{n\log(2n)}\to\infty .
$$
Then for any sufficiently large fixed power $L$ there is
a distance $d$ with a fraction $n^{-O(1)}$ of the ordered
pairs at distance $d$ satisfying
$$
   E(X,Y)=-2,\qquad
   \big|T(X)\cap T(Y)\cap\mathcal R\big|=1,                    \tag{1}
$$
where $T$ is the [typical point assignment](Typical-Assignment.md#the-result)
and $\mathcal R$ consists of all retained names with
error probability at most $n^{-L}$. The one name in (1)
is stationary, meaning its owner lies outside
$X\triangle Y$. The exponent in the density lower bound
can be taken absolute. The distance $d$ need not be bounded.

The proof uses a grid of pairs from a single random
geodesic. With two shared rare errors, either a step
along the grid propagates the two errors or an exchange
gives a pair with just one. The case with one omission
and one surplus uses a cross comparison on the grid.

## Two rarity cutoffs

Fix a large absolute $D$ and take the good set of the
[private error lemma](Private-Errors.md#the-interval-for-all-good-pairs)
with exceptional measure at most $n^{-D}$. Denote the
private set by $U(X)$. Choose $L$ so large that every
error in $\mathcal R$ is private wherever it occurs at
a good vertex. This is possible from the
[thresholds defining recorded names](Private-Errors.md#recording-a-vertex)
since every recorded name has probability at least a
fixed inverse polynomial. Use the same assignment and take
a second splitting with every private name in $\mathcal R$,
using rarity exponent $L+1$. Call the latter private set
$U_0(X)$. Intersect the two good sets. We now have
$$
       U_0(X)\subseteq T(X)\cap\mathcal R\subseteq U(X),
                \qquad |U(X)|\le2 .
$$
For any two good vertices and $V=U(Y)$ or $U_0(Y)$ we have
$$
        -1\le E(X,Y)+2\sum_{a\in T(X)\cap V}
                    (1-2[i(a)\in X\triangle Y])\le4.          \tag{2}
$$
Here $i(a)$ denotes the owner. At deficit two there is
at least one shared stationary name from $U_0(Y)$.
If two rare errors are shared they must both be stationary,
by (2) with $U(Y)$, and they exhaust $U(X)$ and $U(Y)$.

## One step of the grid

Let $E(X,Y)=-2$ with two shared errors $a,b$ in
$\mathcal R$, their owners denoted by $i,k$, possibly
equal. Take distance-increasing exchanges $X\to X'$
and $Y\to Y'$ using disjoint pairs of points outside
$\{i,k\}$. Each removes a point in $X\cap Y$ and adds
a point outside $X\cup Y$. Assume the radius-two
neighborhoods of $X,Y$ are good, and every comparison
between these two neighborhoods has excess at least
$-2$. Suppose at least four common points on each side
are available.

We will prove that at least one of the following holds.

* Some pair in these neighborhoods satisfies (1).
* One of $(X',Y)$ and $(X,Y')$ has excess $-2$ and
  still shares the two rare errors $a,b$.

If either step has excess at most zero, moving just
that end gives excess at most $-2$, hence exactly $-2$.
The fixed endpoint has just the two rare errors, so
(2) gives the alternatives. Assume both steps are
full. By (2) applied to each step, each must correct
at least one of $a,b$, since otherwise the upper bound
would be exceeded.

### A common correction

Suppose a name is corrected by both steps. Their
changes overlap on it, giving
$$
                  E(X',Y')\le-2+1+1-2=-2 .
$$
Here we use $d(X',Y')=d(X,Y)+2$. Both steps avoid
all names of $P(X)\triangle P(Y)$, since changing
any of those names at one end would already give
excess at most $-3$ against the other. The two steps
therefore have exactly one common change. Any stationary
error now shared was already shared, since its owner
did not move in either step and a new agreement would
require a change on $P(X)\triangle P(Y)$ or a second
common change. The corrected name is gone. This gives
(1) at $X',Y'$.

### Different corrections with owners on the same side

Assume the two steps correct different names with
no common correction. If $i,k$ are on the same side,
complement if necessary so $i,k\in X\cap Y$. Thus
$a,b$ are omissions. Write $j$ for the arrival at
$X'$ and take a second spare $l$ outside $X\cup Y$.

First suppose $i=k$. By the
[moving-owner comparison](Saturated-Propagation.md#the-price-after-moving-the-shared-owners)
for $Z=X-i+j$ we have
$$
          -1\le -2+E(X,Z)-2S\le-1-2S ,
$$
where $S$ counts the errors among $a,b$ at $Z$.
Thus the step is full and neither name is gained.
A full step uses the entire [gain list on its arrival](Signed-Intervals.md#separation-by-the-departing-and-arriving-points),
so neither can be gained at $X'$, impossible.

Suppose $i\ne k$ and take $Z=X-i-k+j+l$. The same
comparison gives $E(X,Z)\ge1+2S$, so $S=0$ and
neither omitted name is present at $Z$. In two steps
from $X$ to $Z$ no change can be undone since that
would give $E(X,Z)\le0$. Hence the step from $X$ to
$X-i+j$ does not gain either name. This step cannot
be full since the arrival $j$ allows a gain at $X'$
of one omitted name. It therefore extends the pair
to excess $-2$. As the owner $i$ now moves, the
only possible shared stationary rare error from $Y$
is on $k$. This proves (1).

### Different corrections with opposite owners

Interchange ends if needed so $X'$ gains the omission
$a$ with owner $i\in X\cap Y$ and $Y'$ loses the
surplus $b$ with owner $k$ outside $X\cup Y$.
The step $X\to X-i+k$ moves both owners. By the same
one-step comparison it is full and clears both errors,
so it retains the name $b$.

Take $Z=X-i+j$ where $j$ is the arrival at $X'$.
If this step is not full we get (1) at $(Z,Y)$ as
above, since $i$ now moves. Otherwise its loss list
agrees with that of $X\to X-i+k$ and its gain list
agrees with that of $X\to X'$. Thus $Z$ contains
**both** $a,b$, with both owners absent. These two
errors exhaust $U(Z)$ since both are rare.

The steps to $Z,Y'$ are disjoint, hence $E(Z,Y')\le0$.
But $Y'$ retains omission $a$ and corrects $b$. The
one error shared with $U(Z)$ is therefore on a moving
owner. This contradicts the lower bound of (2) using
$U(Z)$, proving the alternatives.

## Completing the grid

By the [supply of local witnesses](Four-Unit-Copies.md#many-witnesses-of-the-deficit)
and [propagation of three lost units](Saturated-Propagation.md#the-theorem),
at one of the distances $d_0=1,2$ a uniform pair has
excess exactly $-2$ with probability at least $n^{-A}$,
for a fixed absolute $A$. Use $D>A+40$ above.
Start with the uniform pair $X_0,Y_0$ at this distance.

Draw a uniform shortest path from $X_0$ to $Y_0^c$,
writing $m=n-d_0$ for its length. It consists of
disjoint exchanges, with independent random orders
of departures and arrivals. Let $X_u$ use the first
$u$ exchanges at $X_0$, and $Y_v$ use the last $v$
exchanges at $Y_0$, in reverse order but with the
same departing and arriving points. For $u+v\le m$
we have
$$
                        d(X_u,Y_v)=d_0+u+v .
$$
In particular, when $u+v\le m-2$ the next two grid
steps are disjoint.

We may require every radius-four neighborhood about
the grid vertices to be good, and every comparison
of these neighborhoods to have excess at least $-2$,
losing probability $o(n^{-A-6})$. This covers the entire
radius-two neighborhoods even of the pairs found up to
two steps from the grid. Indeed all vertex
laws are uniform, and each pair law conditional on
distance is uniform there by symmetry. This applies
also when taking uniform points in the neighborhoods.
Multiply the bounds on the exceptional probabilities by
the numbers of choices, at most $O(n^9)$ for vertices
and $O(n^{18})$ for pairs. For pairs use
[the three-unit theorem](Saturated-Propagation.md#the-theorem)
at an arbitrarily large fixed power.

If the starting pair has probability at least
$n^{-A}/4$ of already satisfying (1), we are done.
Otherwise with probability at least $n^{-A}/2$ it
is good with two shared rare errors and excess $-2$.
To avoid the two owners throughout the grid, take
the original ordered exchanges and **delete** whichever of them
touch the owners, at most two. Use prefixes and suffixes
of this shortened list through total length $m-t+1$.
In applying the preceding uniform estimates, allow
every deletion pattern of at most two exchanges, at
most $O(n^2)$ fixed patterns. For each fixed pattern
the uniformity by symmetry continues to hold. Thus
the probability cost for this simultaneous test is
still $o(n^{-A-4})$ for vertices and pairs together.
The shortened list has length at least $m-2$, leaving
two available steps whenever the test at a grid
point is needed.

Apply the [one-step alternatives](#one-step-of-the-grid)
while $u+v\le m-t$. Unless we find (1) in the tested
neighborhoods, we can advance one end retaining the
two rare errors and excess $-2$. At total $m-t+1$
this contradicts complementation from distances
below $t$.

We have found (1) with inverse polynomial probability
somewhere in a polynomial number of tests, including
the deletion patterns. At each prescribed pattern and
grid position, draw the two tested points uniformly
from the two radius-two neighborhoods. Their joint
law is uniform conditional on distance. The number
of possible pairs in the two neighborhoods is polynomial,
so at some distance the probability of (1) is at
least a fixed inverse polynomial, as claimed.

## What holds at the single error

In (1) the pairs can be taken with good radius-two
neighborhoods and all comparisons there bounded below
by $-2$, as the proof shows. Write $a$ for the unique
shared rare error, and suppose by complementation that
its owner $i$ is in $X\cap Y$. Then both ends omit
$a$. At **either** end removing $i$ and adding any
$j$ outside $X\cup Y$ is full, does not gain $a$,
and avoids every change distinguishing the two ends.

Indeed $a$ is the unique name in $T(X)\cap U_0(Y)$
by (2). For $Z=X-i+j$ use (3) of
[the owner comparison](Saturated-Propagation.md#the-price-after-moving-the-shared-owners)
with $U_0(Y)$. We have $h=1$, so equality forces a
full step with the moving error cleared. Any overlap
with $P(X)\triangle P(Y)$ would give excess at most
$-3$ against $Y$. The same argument applies at $Y$.
Consequently the omission persists on every
distance-increasing step not moving $i$, by saturation
of the gain list at each such arrival.
