# Four directions on a five-unit interval

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Three errors](Five-Unit-Errors.md#result) ·
[Exchange reversal](Exterior-Freezing.md#a-simultaneous-extension-obstruction) ·
[Direction check](five_directions.py)

## Result

For a minimizing extension of a saving in the
[actual marked setting](Opposite-Slices.md#two-distances), let
$r,q,t$ be the first distances reaching excess three, four and
five. Then
$$
          t=n-2,\quad r\ge4 \qquad\Longrightarrow\qquad 2q\le n .
$$
In particular when $q+r=n$ the last possible five-unit distance
requires $r=3$, since $r<n/2$.

The main issue is a move that exchanges two erroneous names
on one point. We use the same loss row or gain column in
**all** continuations of this move. After excluding two ways
the errors can propagate, nine readings suffice for an odd
map into the circle.

## Where errors can occur

Use the [three-error bounds and notation](Five-Unit-Errors.md#reading-one-interval)
on a shortest five-unit interval with $t=n-2$. At a proper
interior vertex $T$ write $p=d(X,T)$, so $d(Y,T)=t-p$.

There is a vertex $S$ at distance $u$ from $X$ towards $T$
with
$$
                        E(S,T)\ge e+u.                         \tag{1}
$$
For $u=0$ take $X$. For one or two errors cover them with
one or two steps, using [the comparison there](Five-Unit-Errors.md#three-steps-suffice).
The path is long enough since a first step has no errors.

If $u=3$, the three points are distinct and in the same
pool. Take three steps covering them. With $g=E(X,S)$,
if $g\ge2$ all three names are changed, giving
$E(S,T)\ge e-g+6$. At $g=1$ at least two are changed,
giving $E(S,T)\ge e-1+4$. Both bounds suffice.
The same argument works for $v$ from $Y$.
Consequently at three errors $e+u=f+v=4$ and
$t\ge2q+3$.

Suppose now that $2q>n$. Consider the central band
$$
       b\le p\le t-b,\qquad b=t-q+1\ge2,\qquad t-2b=2q-n\ge1.
$$
Both distances are below $q$. By (1)
$$
             e+u\le3,\quad f+v\le3,\quad u+v+2w\le1 .         \tag{2}
$$
In particular there is no constant error. Use a
[family with fixed core](Five-Unit-Stars.md#a-star-of-deficient-pairs).
Write $X=Iap_0$, $Z=Icd$, $Y=Da$ and $J=D-p_0$.
Our actual vertices are $a+p_0+x$ with $x$ a $t$-set of
$I\cup J$ having $p$ points of $J$. Call the vertex simply $x$
and let $-x$ complement $x$ in $I\cup J$.

Changing the start to any included point of $D$ leaves
$p$ unchanged. Since (2) holds for every start, **all
included $B$ lists are complete**. In a same-rank exchange
within $J$ take an arrival with no surplus. The vertex
gains at least $s$ names and loses at least $s-1$.
Thus $-1\le z\le1$ by the [two capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).


## Fourteen states

Write $F$ for either $Q$ or $W$. A sign $+$ means one
surplus on a missing $I$ point, $-$ one omission on a
present $I$ point, and $b'$ a surplus on a missing $J$ point.
Call the point of an error its mark.

| Reading $H$ | Allowed errors |
|:---|:---|
| $R$ | none, $b'$ |
| $LRF$ | none |
| $RF$ | none, $+$ |
| $RPF$ | none, $-$ |
| $PF$ | none |

Indeed $\{e,f\}=\{2,3\}$ and $h=|H\triangle\{L,R,P\}|$
is two or three by (2) and
[the distance identities](Five-Unit-Errors.md#reading-one-interval).
At $e=3$ or $u=1$, $L$ is absent. Otherwise compare with
the first step from $X$ through the possible error. One
gets excess at least four at distance $p-1<q$. Similarly
at $f=3$ or $v=1$, $R$ is present.
Thus clean readings at $h=2$ contain $R$, and those at
$h=3$ omit $L$. With an error both conditions hold, with
$u=1$ at $h=3$ and $v=1$ at $h=2$. Use
$z=|H|-2$ plus the signed error and the offset bounds.

At opposites $x,-x$ and across an edge $x,y$ in the band,
$$
                   E(x,-x)\ge1,\qquad E(x,-y)\ge1 .           \tag{3}
$$
Indeed the complementary distances on the whole ground
are two and three, below $r$. Only the second inequality
uses $r\ge4$.


For any two vertices the excess is the reading distance
plus one for each error on a point with unchanged membership
and minus one for each on a point whose membership changes.
If the very same name is erroneous at both vertices, discard
both corrections. In particular opposite readings differ.

## Propagation with the same final letter

We cannot have opposite states $RPF-$ and $RF+$.
Suppose they occur at $x,-x$ respectively. By (3) the two
errors use the same name $\alpha$ on a point $i\in x\cap I$.
Consider any step to $y$ retaining $i$.

At $y$ the omission persists or the error must be on a
moving point. Indeed a different stationary error would
cost two, and a clean $y$ would have to read $RPF$,
giving zero excess against $-x$. If the omission persists
the reading is unchanged. With an error on a moving point,
the reading changes by at most one. A surplus at $RF$
would give zero excess against $-x$. Thus $y$ reads
$RPF-$ with the same omission or one on the arrival.

Likewise at $-y$ a clean $RF$ would have zero excess
against $x$, and again a changed error requires a moving
point and at most one reading change. The only additional
reading possible besides $RF$ and $RPF$ is $R$ with
surplus on a $J$ point. This has zero excess against $y$.
Hence the states at $y,-y$ are as before, still with a
common erroneous name.


Every choice containing $i$ therefore reads $RPF-$.
Indeed follow a shortest path to it inside the band.
Match points within their pools first and then change
rank monotonically. The current mark stays at $i$ or
moves to a newly inserted point, so it never leaves on
a later step. No different mark $j$ can occur. Otherwise
the same conclusion holds throughout the half containing
$j$, which intersects the opposite half missing $i$.
There are at least two present and two absent points
in each pool. Thus the erroneous name is constant on
the half containing $i$ and, by opposition, on the other
half as well. Inserting or deleting $i$ within its pool
now gives $E(x,-y)=0$, contrary to (3).

## Propagation with different final letters

Nor can an edge $x,y$ have states $RPF-$ and $RG+$
where $\{F,G\}=\{Q,W\}$. Their readings differ in three
names. Both errors must save a change, and they must be
different names. The only point that can serve both
purposes is the departing $i\in I$ in $y=x-i+j$.
Call the omitted name $\alpha$ and the surplus $\beta$.
This is a full edge.

Every $x-i+l$ in the band still contains $\beta$ since
it is outside the complete loss list at $x$ on removing
$i$. Thus each has a surplus on $i$, and all read $RG$.
Indeed they are pairwise adjacent, and with the same
surplus the readings cannot differ by two. Likewise every
$y-h+i$ still omits $\alpha$, as it lies outside the
complete gain list at $y$ on adding $i$. Thus all read
$RPF$ with that omission.


The graph in the band consisting of exchanges of $i$
is connected. Among choices containing $i$, a step
$x\to x-h+l$ keeping $i$ factors through $x-i+l$.
The intermediate rank is allowed except when both
$h,l\in J$ and $x$ is at the top rank. Then first
exchange $h$ for an absent $I$ point, then exchange
that point for $l$. Both new steps factor as claimed
since the band has positive width. This connects
the half containing $i$, and every other choice has
a neighbor there.

Thus the states, including their erroneous names, are
constant on the respective halves. Once again $x,-y$
have identical states and excess zero, impossible.
This last conclusion would also follow without $r\ge4$
by [freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction).
Indeed in this reversal the edge changes just the two
moving lists with $\alpha,\beta$ deleted and the three
reading differences. These names all distinguish each
vertex from its opposite. At both vertices the opposite
excess is one. Hence the two simultaneous exterior
paths replacing $ap_0$ by $cd$ have excess two and
preserve all the edge differences between their endpoints.


## A square of directions

Use the following matrix in the order
$R,LRQ,RQ,RPQ,PQ,LRW,RW,RPW,PW$ for rows and columns.
At $x$ use the row of its reading and the column of
the reading at $-x$. The digits indicate successive
quarter turns on the unit circle.

~~~text
-00103222
2-2102222
20-102222
333-03322
2222-2222
10010-111
000103-11
0000033-2
00000330-
~~~

Opposite entries give opposite directions. Adjacent
positions **never give opposite directions**. Here
is the full finite check, implemented in
[five_directions.py](five_directions.py).

At each of $x,-x,y,-y$ record a state in the table
and, for an error, whether its point moves on the
exchange. Test the two opposite pairs, the two steps
and the two cross pairs $x,-y$ and $-x,y$.

* At opposites require reading distance minus the number
  of errors at least one. Allow the errors to cancel
  if the signs are $+,-$ and the two movement bits
  agree. Exclude the first propagation case.
* On a step add one per stationary error and subtract
  one per moving error. Allow two stationary errors of
  the same type to cancel. Require the result at most
  $1-|z+z'-1|$, the step bound using both offsets.
  Exclude the second propagation case.
* Across the step subtract one per stationary error
  and add one per moving error. Allow stationary
  errors of types $+,-$ to cancel. Require at least one.

Cancellation of two moving errors can only make the step
test or the cross test harder, so is unnecessary in these
tests. Allowing each test to choose its own favorable
cancellations enlarges the set of possibilities.


Run `python3 -B five_directions.py`. The check has 200
possible opposite pairs with movement bits, 4,600 ordered
transitions and 1,036 ordered quadruples of readings.
There is no forbidden pair of directions.

## The sphere in the band

Use [central faces from scores](Four-Step-Faces.md#central-faces-from-scores)
with polynomial degrees one through three on the $2t$ points
in alternating pool order. This gives an odd map of $S^2$
into faces of the hypersimplex with at most three free
points. Every vertex used satisfies $|2p-t|\le2$, since
the chosen points have at most two runs. When $t$ is odd
this improves to one by parity. Hence all these vertices
are in the band even when it has just two ranks.

Each such face is a point, an edge or a triangle.
Extend the directions affinely over each face. Its
vertices are pairwise adjacent, so their directions lie
in a common closed quarter circle. The extension is odd
and nowhere zero. This contradicts Borsuk–Ulam in
dimension two and proves the result.
