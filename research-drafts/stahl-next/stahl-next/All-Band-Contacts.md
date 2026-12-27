# An imperfect contact in every remaining band

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Forced error](Impure-Contact.md) ·
[First two thresholds](Opposite-Slices.md#two-distances)

## Result

For every saving in the [actual marked setting](Opposite-Slices.md#two-distances),
assume just
$$
                           q+r=n+1.
$$
In **every** [central polynomial construction](Nearest-Ordinary.md#a-necessary-contact)
for every shortest four-unit interval oriented with both offsets
one, some edge $x,y$ of a face used has the following properties.

* The readings at $x,-y$ are equal and ordinary.
* At least one of $y,-x$ has an error.

Here $-$ is internal complementation and the exterior is $K$
throughout. The [contact array conclusions](Contact-Arrays.md#a-directed-graph)
hold on the full band $|2p-q|\le4$ as well.

Indeed put $m=r-1=n-q$. We have $q\ge2m+1$ by
[opposite slices](Opposite-Slices.md#two-distances).
For $q\ge2m+3$ the assertions are [already proved](Impure-Contact.md#result).
It remains to treat
$$
                        q=2m+1,\ 2m+2 .
$$
Here $m\ge4$ since $n\ge13$ by the
[known prices through eleven](Four-Exchanges.md#the-price)
and [twelve-point signs](Twelve-Signs.md) via the
[path bound](Cut-Paths.md#an-integer-inequality-on-every-path).
In particular $r>3$. Our band now runs from $m-1$ to $q-m+1$.
The extra ranks allow new erroneous singletons. The key
is that each faces an ordinary reading that **cannot occur
within two steps on its own side**.

## The extra ranks

Keep the [four remaining names](Three-Residual-Colors.md#the-lists-and-four-remaining-names)
$L,P,R,Q$ (writing $P,Q$ for $P_0,Q_0$), the natural lists
$A_i,B_j$ for $i\in I,j\in J$, and the notation
$X=IK,Y=JK$. At an internal choice $W$ let
$p=|W\cap J|$, and call the departed $I$ and arrived $J$
points selected. A surplus or omission refers to one name
of a point list. Call a clean singleton or pair ordinary.

For $p=m-1,m$ the following table contains every possibility.
There is no error outside the natural lists.

| Reading | Error |
|---|---|
| $L,P,PR,PQ$ | None |
| $\varnothing$ | Surplus on a selected $A_i$ |
| $PQ$ | Omission on a selected $B_j$ |
| $P$ | Surplus on an unselected $B_j$, only at $p=m-1$ |

Use the reversed table at $q-p$, interchanging the roles
of $I,J$, $L,R$ and $P,Q$. Call the last case and its
reversal exceptional.

To prove the table write $e=E(X,W)$. Since $p<r$, we
have $e\le2$. Since $E(W,Y)\le3$ and the sum of these
excesses is four plus twice the number of changed names
outside the endpoint difference, there is no such change
and $e=1,2$. Use the [initial-rank inequalities](Three-Residual-Colors.md#initial-ranks),
without assuming any bound on the offset.

When $e=2$, comparison with every first step from $X$ on
selected indices forces all selected lists correct and $L$
lost. Thus $e$ is the distance of the reading from $LP$
plus the number of errors on unselected lists. A clean
vertex reads $PR$ or $PQ$. Otherwise the reading is $P$
with one error. Choose unselected $i,j$ including the
erroneous point. Then
$$
                         E(W,X-i+j)=-1
$$
at distance $p+1$, since $L$ and the erroneous name are
both changed from $X$. Hence $p=m-1$. Complementing
$X-i+j$ on the whole ground gives a shortest four-unit
interval, so $W$ has offset one, opposite the zero
offset of $X-i+j$. Here we use
[the full-list conclusion](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)
at distance $q$, valid since $m<r$. This leaves just the
surplus asserted.

When $e=1$, comparison from $Y$ forces all unselected
lists correct and $R$ absent. If $L$ stays, the selected
lists too are correct by comparison from $X$, giving
$L$ or $LPQ$. If $L$ is lost, the distance of the reading
from $LP$ is one plus the number of errors. Thus the
readings are $P$ with no error, $\varnothing$ or $PQ$
with one error, or $Q$ with two. In the last case the two
errors have the same orientation by the
[selected-list test](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)
and give nonordinary offset. Two errors are already
[excluded](Error-Selectors.md#two-errors-are-impossible)
at $p=m$. At $m-1$ take a forward step to rank $m$.
It avoids both selected marks. At the next vertex an
error on a moving list is necessary by the capacities
at the old offset. This uses the sole error there, and
cannot keep reading $Q$ by the preceding list of cases
at rank $m$. Correcting the two old errors, changing a
reading bit and making at least $2s-1$ natural changes
exceeds the step bound.

An omission at the empty reading would give offset $-2$,
impossible by the loss bound on a step avoiding the mark.
A clean $LPQ$ or a surplus at $PQ$ has offset two.
Make a step preserving rank, removing and adding points
of $I$. The gain capacity $s-1$ requires an omission
on the arriving list, which is an unselected $A$ list
at the new vertex. This was excluded in both cases of $e$.
This proves the table.

## Separation across an exceptional vertex

Suppose $W$ exceptional at $p=m-1$, with surplus
$\beta\in B_j$. Its exact internal antipode must be
ordinary with one of the readings
$$
                              R,Q,LQ.
$$
Indeed on the reversed table every possible error there
differs from $\beta$, since $j$ is present at $-W$ and
the only possible omissions are on $A$ lists. Two errors
would both cancel natural changes, and the readings differ
in at most two bits, contrary to strict positive excess.
An ordinary $PQ$ is also too close.

None of the three displayed readings occurs at an ordinary
vertex within distance two of $W$ on its own side. The
table excludes them through rank $m$. For a vertex $Z$
of rank $m+1$ at distance two, take the two departures
and two arrivals from $W$ to $Z$. Use one departure
$i$ and an arrival $l\ne j$, and put $U=W-i+l$.
This step is full. Indeed choose an unselected
$h\in I$ different from $i$. As above $W,(X-h+j)^c$
is a shortest four-unit interval, and $U$ is a first
step in it.

The rank-$m$ table requires losing $\beta$. The step
loses $s+1$ and gains $s$ names. Thus $U$ is either
clean at $P$, empty with a surplus on $A_i$, or at $PQ$
with an omission on $B_l$. For clarity, without an error
all capacities are used on the moving lists and $\beta$.
An off-step surplus would cost another gain and an
off-step omission another loss. The remaining two
on-step possibilities are exactly the indicated rows
of the table. On the last step to $Z$ neither possible
mark moves. A clean $P$ differs from any of $R,Q,LQ$
in at least two bits, and the other two possibilities
differ in at least one while requiring an error correction.
All exceed the step bound to such an ordinary $Z$.
This proves the separation, also with the roles reversed.

In particular **no contact has an exceptional target**.
If $y$ were exceptional in a contact $x\to y$, the
reading opposite $y$ would occur at $x$. The same applies
to $-x$. Consequently the [contact arrays](Contact-Arrays.md)
apply on this enlarged band. At every use of the
one-error orientation for a target the exceptional row
is unavailable. Elsewhere the array proof uses only
the steps, clean ordinary readings and the distances to
the endpoints, with both internal ranks at least two.

## Lower faces and ordinary diameter

Assume all contacts within the polynomial faces have
both targets clean. We use the [pure-contact proof](Impure-Contact.md#lower-faces-and-the-six-point-grids).
By separation no paired face of diameter at most two
contains an exceptional vertex on either side. Thus all
the lower paired-face arguments apply. In detail, the
table at a nonexceptional extra vertex gives precisely
old allowable states with their old orientations.
Comparisons of such states use only the step capacities,
the exchange test and the excess bounds, all unchanged.
Clean empty and triple vertices occur only inside the old
band, where their neighbor tests remain valid.

All ordinary readings on either side of a face have
Hamming diameter at most two since face diameter is at
most three and $r>3$. On each side there are at most
three ordinary readings by the
[shortest-path argument](One-Step-Faces.md#at-most-three-ordinary-readings-when-the-diameter-bound-holds).
Indeed in its four-singleton alternative a shortest
path from clean $P$ to clean $Q$ has length at most three.
An exceptional vertex inside would be within distance
two of the forbidden clean $Q$ or $P$, respectively.
So the same argument applies without encountering one.

## The forced extension in the six-point check

The paired $J(6,3)$ calculation in
[the pure-contact proof](Impure-Contact.md#lower-faces-and-the-six-point-grids)
allows all ordinary target insertions as before. Its
[two grids](Adjacent-Ordinary.md#the-two-grids) already
allow arbitrary surplus locations in the normalization.
The only change to check is the
[forced extension](Adjacent-Ordinary.md#a-forced-extension)
from an erroneous grid cell $u$ to a clean middle reading
$v$ across the two sides. Write $-v,-u$ for the respective
targets. The two steps have common gains in the grid
normalization.

* If $u$ itself is exceptional, the grid is in the
  original singleton normalization. The opposite $-u$
  is ordinary. It cannot be the same singleton or the
  middle pair, by positive excess against a list error.
  Hence it is the other endpoint, as required.
* If $-u$ is exceptional then its opposite $u$ would be
  ordinary, impossible.
* If $-v$ is exceptional, we must be in the case of
  complemented grids with two original pair endpoints.
  Indeed in the singleton case the new offset is zero,
  whereas an exceptional vertex has offset one. By
  symmetry let $-v$ have reading $Q$ at high rank
  $q-m+1$. Then $v$ reads $P$, the only possible
  singleton at the opposite low rank among the choices
  $P,Q$ for the middle of two pairs including $PQ$.
  Here $u$ originally reads $PQ$ with an omission,
  since it was an erroneous pair endpoint in the grid.
  Thus $u\to -v$ loses $P$. The common gains after
  normalization mean common losses before normalization,
  so $v\to -u$ loses $P$ as well. But $-u$ is at rank
  $m-1$ or $m$ and has offset one, requiring $P$ by
  the table. This is impossible.

With none of the four vertices exceptional the old
calculation applies verbatim.

For the [two-surplus test](Impure-Contact.md#lower-faces-and-the-six-point-grids),
if either initial surplus is exceptional, its opposite
is clean at the other endpoint by the first bullet
above. This gives one of the two clean insertions of
that test. Otherwise its argument is unchanged since
the targets have offset zero and cannot be exceptional.

This verifies both extensions, so the same finite check still rules
out proper subfaces with all three readings on both
sides. The [six-coordinate argument](Adjacent-Ordinary.md#the-six-coordinates)
now gives the contradiction as before.
