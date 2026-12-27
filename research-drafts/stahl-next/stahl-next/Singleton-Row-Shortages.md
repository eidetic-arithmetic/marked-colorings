# Singleton matches have full exterior rows

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Pair exclusions](Center-Restoration.md) ·
[Exterior comparisons](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)

## Result

Use a minimizing extension and $q+r=n$ as in
[center restoration](Center-Restoration.md#result).
On a full shortest four-unit interval oriented
with offsets one, every exact match in the central
band is a clean singleton. **The common exterior
loss lists at that match are all full.**

Use the [exterior setup](Matched-Exterior.md#result).
Suppose $xK,-xK$ both read $a$ with $a\in LP$,
up to interchanging the original endpoints. Write
$a'$ for the other member of $LP$, and $N_i$ for
the internal lists with union $U$. Suppose there
is a short exterior row. All columns are full.
Write $G_v$ for the common gains of size $s$ there.
The full gains at $xK,-xK$ are $G_v+\gamma,G_v+\delta$
with two different repeated extras. Indeed any two
gain lists at a given start must meet, and off-column
disjointness against the other start permits only the
extra to repeat. The common lists and the two extras
therefore cover all names off $U$ absent at the match.

Call $T=K-u+v$ active if $u$ is short. Write $D_u$
for the common loss list and $\alpha,\beta$ for
the two exclusive losses of that row. Thus the
changes at this cell are
$$
         D_u\sqcup G_v+\alpha+\gamma,\qquad
         D_u\sqcup G_v+\beta+\delta .
$$
The new interval $xT,-xT$ has full lists with
endpoint offsets one and distinguishing names
$U$ and the four displayed extras. Its two loss
extras $\lambda,\mu$ and its common lists are
independent of $v$ by
[alternating shortages](Alternating-Shortages.md#result).
As before a name transfers between the two sides
on an internal step only via the new common lists.
A loss extra cannot transfer.

## The states on an internal step

Take $y=x-i+j$ with $i,j$ in one pool. Use
$f=E(yK,-yK)$, the distinguishing names $M$ of
these two starts and the [two inequalities (1)](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
The new vertices $yT,-yT$ have offset zero.
Hence $f=0$ requires offsets one at both old starts.
Here are their possible states. The last column
gives the offset, and $k$ denotes a new residual
name.
$$
\begin{array}{c|l|r}
 A & a\text{ clean}&0\\
 B & ak\text{ clean},\quad k\in RQ&1\\
 H & a\text{ with a surplus},\quad a=L&1\\
 Z & \varnothing\text{ with a surplus on the departure}&0\\
 S & k\text{ with a surplus on the departure},\quad
         k\in LR,\ k\ne a&1\\
 C & PQ\text{ with omission on the arrival},\quad a=P&0\\
 J_0 & LPQ\text{ or }RPQ\text{ with omission on the arrival},\quad a=P&1
\end{array}
$$
Indeed by the [band tests](Static-Exterior.md#result)
and [clean neighbor rule](Three-Step-Faces.md#the-other-clean-vertices),
a change of reading with an error requires
the moving mark. The loss capacity $s$ forces
a surplus on the departure if $a$ is lost.
Without a reading change an error can only be
an internal surplus at $a=L$. With $a=P$ there
would also be the possibility $PQ$ with a surplus
on the departure at offset two. But choose a column
with $Q\notin G_v$. All $s$ names of $G_v$ would
be gained on the step to $T$, since they agree
at $xT,-xT$ and are absent at the old state.
Offset two precludes this gain.

In particular at any active row, on going to $T$
one can choose $v$ so that $G_v$ exhausts the gains
from either specified old state. Indeed avoid its
at most two new residual names. At the resulting
offset zero there are at most $s$ gains by the
reverse loss capacity.

## Both extras are removed again

We show
$$
                    \lambda=\gamma,\qquad \mu=\delta
$$
in every active row. Suppose first $\lambda\ne\gamma$.
Choose same-pool $i,j$ so none of the four extras
transfers. This excludes at most two departures
and two arrivals, with each part of each pool of
size at least three. Then along $xK,xT,yT$ the
changes are disjoint, since among the first changes
only $\gamma$ could be lost as the new loss extra.
Thus all paths through the distance-two interval
are full and use only these changes.

In particular $xK\to yK$ gains $s+1$ names.
At most $s$ can be in $U$, by the gains on
$xT\to yT$. Outside $U$ only $\gamma$ is possible
since this works at every $v$. Thus the gains
are $N_j+\gamma$ by the table. If $\mu\ne\delta$
as well, take the two mixed steps from $xK,-xK$
removing $u$ and adding $j,i$ respectively.
They are full and so have these prescribed gains
$N_j+\gamma,N_i+\delta$ and losses
$D_u+\alpha,D_u+\beta$. Their targets have
distance $q-1$ and differ on all internal lists
except $N_i,N_j$ and on the four extras. This
contradicts minimality of $q$.

Thus $\mu=\delta$. We use the [count for a single
restoration](Outside-Pairs.md#a-shorter-exclusion-of-a-single-restoration)
with gains in place of losses. All internal arrivals
$j$ except at most one transferring $\alpha$ have
known gains $N_j+\gamma$, by taking any same-pool
departure avoiding $\gamma,\beta$. For all these
$j$ and all $i$ except at most one transferring
$\gamma$, disjointness holds along $xK,xT,yT$,
including across pools. Thus the steps at $xK$
with $i\to j,i\to v,u\to j$ all gain $\gamma$.
Including all purely exterior steps gives
$$
                r^2+(q-1)(n-1)+(q-1)>n^2/2 .
$$
Even at the possibly excluded arrival $j$, take
a same-pool $i$ avoiding $\gamma$. The vertex
$yT$ still has $\gamma$. Choose $v$ exhausting
the gains from $yK$ by $G_v$, so $yK$ already
has $\gamma$. Thus every arrival gains $\gamma$
on some step and the absent name is optional
by the complement of the [modification test](Single-Restoration.md#minimizing-the-sum-of-distances).
This contradicts minimality. The other side is
identical.

## An internal cell without a transfer

Fix a short row $u$. Now the only possible
transfers are of $\alpha,\beta$. Call a same-pool
cell $i,j$ ordinary here if neither transfers.
There is at most one excluded $i$ and one excluded
$j$. At every cell, among the names off $U$ absent
at the match, $yT,-yT$ have exactly $G_v$.
In particular an old additional residual name
disappears outside its possible common gain column.
At an ordinary cell, off $U$ the changes relative
to the original match are the same $s$ losses
$D_u+\alpha,D_u+\beta$ as at the exterior step,
respectively, and the $s$ gains $G_v$. Hence
each new vertex has the reference number of names
on $U$.

Take an ordinary cell. Neither old state can
have an omission, since there is no gain in $U$
on taking a column exhausting the gains by $G_v$.
For the remaining possibilities compute $f$ as
the reading distance minus one per surplus.
Indeed two surpluses would be on names of
opposite natural memberships and hence distinct.
If the two sets of new residual names differ,
$f\ge2$ is necessary by (1), since a difference
there disappears. Also $f=0$ requires both
offsets one.

These conditions leave only
$$
             B,B\text{ with different }k,\qquad
             B,S\text{ in either order}.
$$
To verify the list, $A$ has offset zero and gives
$f\le1$ with every state, positive only with a
disappearing difference. The same holds for $Z$.
With $H$ all cases give $f\le0$ and equality
requires a disappearing difference. Two $S$ would
have the same $k$ by the [surplus orientation](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces)
since both departures belong to one pool. Two
equal $B$ are excluded by
[center restoration](Center-Restoration.md#result).
Thus $f=2$ unless $B,S$ have the same $k$, in
which case $f=0$.

At least one side is now a clean $B$, so on
$U$ it must keep all reference values at $T$ by
the gain count. The new values on $U$ are opposite
on both sides, since all changing names there
are on the new common lists. Thus they are all
natural and any surplus has been corrected.
Comparing $xT\to yT$ therefore identifies both
new common lists at this cell as $N_i,N_j$.

There is only one short row. Otherwise compare
opposite sides at two different short rows. Choose
different columns avoiding the respective $k$ in
their common gain lists, possible as $r\ge3$.
Each step loses the old additional name. At $f=2$
these are different names of $M$, giving at least
$1-1-1+4=3$ in the off-row inequality (1). At $f=0$
the two losses coincide, also impossible there.

## Orientation at ordinary cells

Since there is only one short row, neither side
can lose $a$ in every row. Indeed a full row's
losses are common, precluding the name elsewhere
on both sides. Thus every gain list on each side
hits $RQ$ by the [three-set test](Matched-Exterior.md#the-state-and-its-exterior-changes)
for $a,R,Q$. Avoiding the at most two columns with
$R,Q$ on common lists shows that the repeated
extras are precisely $R,Q$. Orient them as
$\gamma=R,\delta=Q$.

Fix an ordinary cell. Use columns avoiding $a'$
in $G_v$, of which there are at least two.
At the active row both steps from the old states
are full, gaining $G_v$ and losing the additional
name $k$. Indeed at a clean $B$ the losses are
the original exterior loss set and $k$. At $S$
the original loss set on that side must include
$a$, since $a$ cannot be gained. The step thus
loses the other $s-1$ names, $k$ and the corrected
surplus name, say $b$.

Consider first $f=2$. Compare each step in a full
row $w$ to the opposite active step in a different
column, both columns avoiding $a'$. Since the
opposite active step loses a member of $M$, by (1)
the full-row step has nonnegative excess and cannot
touch any other member of $M$. The step on the clean
$B$ side also cannot lose the possible $b$, since
the opposite active step already loses it and this
further common change is forbidden by (1).

Thus on the $B$ side all $U$ values remain natural
and $k$ stays present. Comparing with the corresponding
vertex obtained from the match at row $w$ leaves
at most one difference off $U$. If $k$ differs from
the repeated gain extra on this side, that vertex
lacks $k$. All its $s+1$ gains from the match
would then have to be present on the $B$ side
as well, impossible from offset one. Hence on a
clean side $k$ is the corresponding repeated extra.
Moreover the changes in the full row on this side
differ by at most one from $D_w\sqcup G_v$,
so contain this whole set by nonnegative excess.
For two clean sides this last conclusion applies
in every column, as no $a'$ occurs at either start.
With $S$ opposite it also applies to the clean
side in every column by taking the opposite active
step in a different column avoiding $a'$.

At $S$, $a$ stays absent and $k$ present on the
full-row step. In fact $a$ belongs to the active
loss set on this side and thus is outside $D_w$.
Hence the corresponding vertex from the match has
$a$. If it lacked $k$ there would be two differences
off $U$. A discrepancy at $b$ can save at most one
of the $2s$ differences on $U$. Thus every other
value off $U$ must coincide, again requiring all
$s+1$ gains from offset one. We conclude that $k$
matches the repeated extra at $S$ too.

Finally suppose $f=0$, so $B,S$ have the same
$k=R$. On both sides all steps in full rows are
full and use the same gains $G_v$ identified in
the active row. Choose the column to avoid $a'$.
The name $k$ stays present by off-row disjointness
against its loss on the opposite active step.
On the clean side $b$ too stays present, by
off-row disjointness against its correction. So
the $B$ side must be the $R$ side as before. On
the $S$ side $a$ stays absent since it distinguishes
the old starts. The comparison with the vertex
from the match now differs on $a,R,Q$, too many
even allowing one saved $U$ difference. This excludes
$f=0$.

Consequently the first side at $K$ has $B$ or
$S$ with $k=R$, and the second always has clean
$B$ with $k=Q$.

## One possible transfer

Consider a same-pool cell transferring just one
of $\alpha,\beta$. One new side loses both exclusive
names relative to the match, the other neither.
The former has **one more than the reference number**
of names in $U$. Thus on that side the old state
has a surplus, by taking a column exhausting its
gains by $G_v$. Call this the surplus side. Its
internal arrival is nonexcluded, since the transfer
uses its departure.

The surplus state must be $S$. Indeed the preceding
elimination of $H$ still applies, since $H$ requires
$a=L$, excluding both $C,J_0$ on the other side.
The same elimination of $Z$ applies except against
$C,J_0$. Against $C$ we have $f\le2$ and the step
from $C$ has even excess, at most zero. It loses
$Q$ distinguishing the two starts, impossible by
(1). Against $J_0$ we have $f\le3$ and the triple
loses both additional names in a column avoiding
$a'$, also impossible by (1).

At $S$ the internal step gains $k$ and the whole
arriving list. Its complete gains are known from
an ordinary cell on this arrival, since that cell
has $B$ or $S$. Thus $k$ is the repeated extra.
Only $R$ is possible, so the surplus side is the
first side. This rules out transfer of $\alpha$
to the first side, which would have made the
second the surplus side. Indeed if there is a
transfer of $\alpha$, choose a departure avoiding
a transfer of $\beta$.

Thus at most one departure $i$ on the first side
transfers $\beta$. At a same-pool cell using it,
the second side must gain $Q$ on its internal step.
Against $S$ the earlier list leaves only $B,C,J_0$.
The last two already give the assertion. A clean
$B$ with gain $R$ is impossible by adjacency to
a clean $B$ with gain $Q$ in an ordinary cell with
the same second-side departure $j$, since the two
internal lists and both extra gains would differ.

This proves that **every same-pool internal step**
gains the corresponding repeated extra on each
side. So does every exterior step. In particular
the two absent names are optional, since every
arrival has some step gaining its name.

## The mixed steps

We count steps keeping these two names absent.
Use the second side, where all ordinary cells give
$B$. Write $E_w$ for its exterior loss lists,
$D_w$ in full rows and $D_u+\beta$ in the active
row. At $-xK$ all internal departures $j$ have
loss lists $N_j$ and the nonexcluded arrivals $i$
have gain lists $N_i+Q$. For any ordinary cell
the available losses at $-yK$ on removing $w$
include $E_w$ by the preceding calculations in
the full rows and in the active row. Also the
loss lists at $-xT$ for every internal departure
$j$ are $N_j+Q$, by an ordinary cell using $j$.

* On removing $j$ and adding $v$, suppose a step
  from $-xK$ keeps $Q$ absent. Its losses and gains
  are $A\subseteq N_j,B'\subseteq G_v$. From
  $-xT$ in the active row the step to this target
  on removing $j$ loses $Q$ and $G_v\setminus B'$.
  Its loss list therefore forces $B'=G_v$. From
  $-yK$ in an ordinary cell using $j$, the step
  gains $G_v$ and $N_j\setminus A$, so the gain
  capacity $s$ forces $A=N_j$.
* On removing $w$ and adding a nonexcluded $i$,
  suppose $Q$ stays absent. The losses and gains
  are $A\subseteq E_w,B'\subseteq N_i$. From
  $-yK$ in an ordinary cell using $i$ the step to
  this target on removing $w$ loses $Q$ and
  $N_i\setminus B'$. Since the available losses
  already include the $s$ names $E_w$, we get
  $B'=N_i$. From $-x(K-w+v)$ the step must gain
  $N_i$ and $E_w\setminus A$, so $A=E_w$.

Each such step exchanges whole $s$-lists. Thus
its target and $xK$ have excess zero at distance
$q$, forcing all steps from $xK$ toward the
target's complement full. As in the
[mixed pairing](Double-Restoration.md#pairing-the-mixed-steps),
pair the two sides' mixed steps by reversing the
internal point's role and matching $K$ bijectively
to $V$. The paired step on the first side gains
$R$ by its full gain list. Indeed every internal
arrival there has the known gains by an ordinary
cell.

Only $r$ pairs at most are untested. The total
number of steps keeping the two names absent
is at most
$$
                 2qr+r+4p(q-p)<n^2 .
$$
One of the two optional names changes on more
than half the steps at its vertex, contrary to
minimality. This proves the result.
