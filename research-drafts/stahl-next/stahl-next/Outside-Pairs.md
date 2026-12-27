# Among exact pair matches only PQ remains

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Direction of the shortage](Pair-Row-Shortages.md) ·
[The two mixed steps](Double-Restoration.md)

## Result

Take a complementary monotone extension minimizing the
sum of exchange distances in the [actual marked setting](Opposite-Slices.md#two-distances).
Suppose $q+r=n$. On any shortest four-unit interval
with full common lists, oriented with both offsets one,
**the only possible exact pair match in the central band
$r\le p\le q-r$ is $PQ$**.

The [double-restoration theorem](Double-Restoration.md#result)
settles $LR$. By interchanging the original endpoints
it suffices to exclude $PR$. We use the same pairing
of mixed steps, but a triple or a pair with a list
omission is now possible at a neighbor. One row of
the mixed-step argument may have to be discarded.

## First and second exchange notation

Suppose $xK,-xK$ are clean at $PR$. Keep the internal
lists $N_i$ with union $U$. By the [row theorem](Pair-Row-Shortages.md#result)
the exterior interval $xK,xV$ has full row lists $D_u$
and a short column $v$. Write $T=K-u+v$. In this cell
the changes at $xK,-xK$ are
$$
             D_u\sqcup B_v+\alpha+\xi,\qquad
             D_u\sqcup B_v+\beta+\eta .
$$
Here $B_v$ is the size-$(s-1)$ common gain list,
$\alpha,\beta$ are the distinct repeated loss extras,
and $\xi,\eta$ the two exclusive gains, as in
[mixed arrivals](Mixed-Arrival.md#result).
No common gain list contains $L$ or $Q$, since the
partner in the corresponding forbidden two-set $LR$
or $PQ$ would be lost somewhere in these arrays by
the [two-set test](Matched-Exterior.md#the-state-and-its-exterior-changes).

The endpoints $xT,-xT$ have offset zero and give a
shortest four-unit interval with full lists, independent
of $u$ for this column by [alternating shortages](Alternating-Shortages.md#result).
The distinguishing names are $U$ and the four displayed
extras. The gain extras of the new interval are denoted
by $\lambda,\mu$ on the two sides. Call an equality
$\lambda=\alpha$ or $\mu=\beta$ a restoration.
A common list at an internal index can transfer one
of the four names between sides on the exchange through
that index. A gain extra cannot transfer.

Choose a row $u$ with $D_u$ avoiding $P,R$. Temporarily
take only neighbors $y=x-i+j$ with $i,j$ in the same
internal pool. Both $yT,-yT$ have offset one. By
[the band tests](Pair-Row-Shortages.md#the-extra-reading-at-pr)
the possible states at $yK,-yK$ are

* clean $PR,P,R$,
* $R$ or $\varnothing$ with surplus on the departure,
* $PQ$ or $RPQ$ with omission on the arrival.

For the last triple the omitted point must be in $J$.
These states have offset zero or one. As in the
[calculation of available gains](Single-Restoration.md#the-available-gains),
on making the step to $T$ every one of them loses $D_u$
and gains $B_v$. Thus all other present names stay,
and there is room for one more gain at offset one or
two more at offset zero. In particular an old state
containing $Q$ requires $Q$ on its own side at $T$.

## A shorter exclusion of a single restoration

First choose $i,j$ so that none of $\alpha,\beta,\xi,\eta$
transfers. At most two indices are excluded in each pool
of departures or arrivals, which have size at least three.
If $\lambda\ne\alpha$, the steps along $xK,xT,yT$
have disjoint changes as in [the two-step argument](Mixed-Arrival.md#an-internal-step-avoiding-the-four-names).
So every path on their distance-two interval is full
and uses only their changes. In particular $xK\to yK$
is full. It has to lose a member of $PR$, since the
only targets at offset zero are a clean singleton,
the empty reading with surplus or $PQ$ with omission.
Only $\alpha$ is available among $P,R$. Hence
$\alpha\in\{P,R\}$, the empty target is excluded,
and the losses on this step are $N_i+\alpha$.

If also $\mu\ne\beta$, applying this on both sides to
the two mixed steps removing $i,j$ and adding $v$
gives the [forbidden excess four at distance $q-1$](Mixed-Arrival.md#an-internal-step-avoiding-the-four-names).
Indeed the full steps use the specified loss lists
and the original exterior gains in column $v$.

Suppose now $\lambda\ne\alpha$ and $\mu=\beta$.
The reverse situation follows by exchanging sides.
We count steps losing $\alpha$ at $xK$.

* Every exterior exchange loses it.
* All but at most one internal departure $i$ have
  known losses $N_i+\alpha$, since the only possible
  transfer out of $xT$ is $\xi$. For each nonexcluded
  departure use any same-pool arrival avoiding
  $\alpha,\eta$ as above.
* Every internal arrival $j$ except at most one avoids
  a transfer of $\alpha$. For each such $j$, each
  nonexcluded $i$ and **every** $u$, the steps
  $xK,xT,yT$ have disjoint changes, even when $i,j$
  belong to different pools. Indeed their only
  possible overlaps are $\xi$ removed by the new
  departure and $\alpha$ gained by the new arrival.
  Here the common $D_u,B_v$ cannot move on the new
  interval, even for the originally avoided rows.
  Consequently the steps $i\to j$, $u\to j$, and
  $i\to v$ at $xK$ are full and lose $\alpha$.

Thus at least
$$
            r^2+(n-1)(q-1)+(q-1)=r^2+n(q-1)>n^2/2
$$
steps lose $\alpha$, since $q\ge2r-1$ and $r\ge3$.
Even on the possible excluded departure $i$ the name
is lost somewhere. Take the original row $u$ and
a same-pool $j$ avoiding $\alpha$. The vertex $yT$
lacks $\alpha$, and $yK$ loses only $D_u$ on going
there, so already lacked it. Thus $\alpha$ is
[optional](Single-Restoration.md#minimizing-the-sum-of-distances),
contrary to minimizing the sum. This proves **both
restorations in every short column**.

## Ordinary cells in the new interval

Fix a short column and the chosen exterior row.
Call an internal cell ordinary here if $i,j$ belong
to one pool and neither $\xi$ nor $\eta$ transfers.
These are the only names among the four that can
transfer. So at most one departure and one arrival
index are excluded. At **every** internal cell of
this interval, $yT,-yT$ both have $PR$, since each of
these two names is restored or was already present
on both sides. At ordinary cells they have respectively
$\xi,\eta$ as well.

At an ordinary cell an old state with a surplus
cannot reach the new reading by the available gains.
Thus both states at $K$ are clean or have an omission
at $PQ$ or $RPQ$. Only the side receiving $Q$ at $T$
could have such an omission, and even this possibility
requires $Q\in\{\xi,\eta\}$. Put $f=E(yK,-yK)$.
We will use the [remaining-distance and off-row tests](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
In particular when $f\le1$ differences at $K$
persist at $T$, and $f=0$ requires offsets zero at
$K$ by the full first steps.

If both are clean then they are **different singletons**.
Indeed a common $PR$ gives $f=0$ at offset one.
A pair and singleton cannot merge on that singleton's
missing member. For two equal singletons, both sides
gain the same missing member in this column, also
impossible. To spell this out, the exterior interval
at $y$ has excess three and its common row lists are
all full, because $E(yT,-yT)=2$ throughout the
column by the new full four-unit lists. At the chosen
row the losses are $D_u$. In every other column both
sides would have to gain the mate of the missing
member in its original endpoint pair $LP$ or $RQ$,
since that member itself cannot be gained elsewhere.
This follows by comparing from the clean singleton
to the original endpoint not containing it. The full
exterior step must hit the three residual differences
since the distance increases by one and stays below
$q$. There are at least two other columns, contradicting
off-column disjointness.

If one state has an omission, consider it against each
clean state on the opposite side. At $RPQ$ against
$PR$ we have $f=0$ at offset one. Against either
singleton we have $f=1$ and a distinguishing member
of $PR$ disappears as a difference. At $PQ$ against
$PR$ the same persistence test applies. At $PQ$
against $P$ we have $f=0$ and both sides gain $R$.
Use the argument of the preceding paragraph from
the clean $P$. In other columns it cannot gain $R$,
nor can it gain $Q$ since $Q$ distinguishes the two
old states. Nor is there a gain on the internal
lists that could hit the original endpoint differences:
every internal name distinguishes $yK,-yK$ except
the omitted name, and that one is gained by the
opposite side in the chosen column. Indeed the clean
$P$ gains $R$ and its own exclusive gain beyond
$B_v$, so makes no internal list change on going to
$T$. Comparing the internal step from the new four-unit
endpoint, the two new common lists of this cell
are therefore exactly $N_i,N_j$. The other step
uses these lists too, so corrects the omitted name.
Off-column disjointness now gives the assertion.

Thus at an ordinary cell either we have the clean
singleton split or we have $PQ$ with omission
against clean $R$. In both cases $f=2$ and the two
steps from $K$ to $T$ are full, gaining different
members of $PR$ which distinguish the starts.
Consequently there is **only one short column**.
Indeed in another short column, in the chosen row,
both members again occur at both new vertices by
restoration. Compare one step to the other side's
step in the other column, moving the latter to a
different row. It must stay full and retain the same
gain by the [off-row argument](Mixed-Arrival.md#in-particular-two-restorations-require-a-unique-short-column).
The two distinct gains then contradict that same
off-row bound.

## Orientation in the unique column

The common gain lists now cover all absent names off
$U$ except $L,Q$, so these are the two exclusive
gains at $v$. By the two-set test we may orient
the two sides so
$$
        \alpha=R,\qquad \xi=Q,\qquad
        \beta=P,\qquad \eta=L .
$$
In particular $D_u$ avoids $PR$ for every $u$.

At every ordinary internal cell both new common
lists are the original $N_i,N_j$. Indeed at least
one side at $K$ is a clean singleton and on going
to $T$ gains the missing member and its exclusive
gain beyond $B_v$. Thus there is no change on $U$,
and the step from the new four-unit endpoint on
that side identifies both common lists. It follows
that any omission at the old pair $PQ$ is corrected
on going to $T$.

If both old states are clean, the orientation
argument of [double restoration](Double-Restoration.md#the-orientation-and-the-other-columns)
applies. Explicitly suppose the first side retained
$R$, and so the second retained $P$. At an exterior
step $F$ from $yK$ in a different column $w$, compare
to the other side's step in column $v$ in another
row. The latter gains $R$ which distinguishes the
two old states. Thus $F$ has nonnegative excess and
touches no other such distinguishing name by the
off-row test. In particular it avoids $U$ and does
not gain $P$. Starting from $xK$ the step in column
$w$ loses $D_u+R$ and gains $B_w$. Since $F$ keeps
the internal lists and leaves $P$ absent, the two
new vertices differ already on two internal lists
and $P$. Thus $F$ would have to lose $D_u+R$,
exceeding the capacity $s$ at the singleton.
Consequently the two old readings are $P,R$ in
that order in the clean case.

In the omission case only the first side receives
$Q$ at $T$. Thus for every ordinary cell,
$$
                   yK:\ P\text{ or omitted }PQ,\qquad
                   -yK:\ \text{clean }R .
$$
In particular the old loss lists at $xK$ are $N_i+R$
on all nonexcluded departures, and those at $-xK$
are $N_j+P$ on all nonexcluded $j$.
At $-xK$ the available gain lists on the corresponding
$i$ are $N_i$.

For later use, the gains at $-yK$ available for
an exterior arrival $w$ include
$$
             G_w=B_w\quad(w\ne v),\qquad G_v=B_v+L .
$$
For $v$ this follows from the step already used.
For $w\ne v$, compare the step from $-yK$ with the
step from $yK$ in column $v$ and a different row.
The latter gains $R$ distinguishing the old states,
so the former has nonnegative excess and can change
no other distinguishing name. It cannot touch the
possible exceptional internal name either, because
the latter is corrected at $v$ and a further common
change is forbidden by the same off-row test.
Thus on going to $K-u+w$ the two vertices at
$-x,-y$ still differ on the full natural lists,
and have room for at most one other difference.
The changes at $-yK$ therefore differ by at most
one from $D_u\sqcup B_w$, since both internal
choices start off $U$ alike except for $P$, and
the step from $-xK$ loses $P$. Nonnegative excess
forces inclusion of $D_u\sqcup B_w$.

## Which of the two gains can transfer?

On a cell transferring exactly one of $Q,L$, one new
side contains all of $PRQL$ and the other only $PR$
on the four residual names. The side receiving both
gains must previously have had $Q$, by the available
gain count. Its old state thus had an omission at
$PQ$ or $RPQ$.

The triple is impossible. Indeed against clean
$PR$ it gives $f=0$ at offset one, and against a clean
singleton it gives $f=1$ with a disappearing difference
in $PR$. Against an old surplus at $R$ or at the empty
reading, let $t$ be the number of members of $PR$ missing
on that side, respectively one or two. The exterior step
there gains all $t$, with excess $t-1$. Even allowing
the same erroneous name at the two starts, their
excess satisfies $f\le t+1$ by reading distance.
The remaining exterior interval at distance $r-1$
thus has excess at least
$$
                        3-(t+1)-(t-1)+2t=3 ,
$$
impossible.

This rules out transfer of $Q$ from the first side
to the second. Otherwise use its departure $i$
and any same-pool arrival $j$ avoiding a transfer
of $L$. The step from $-xK$ uses losses from
$N_j+P$, so it cannot reach $PQ$ by losing $R$.

A transfer of $L$ to the first side can occur on
at most one column $j$. There the first old step
gives $PQ$ with omission, and the second must
lose $P$. Indeed if the second retained $P$ it
would be clean $PR$ or $P$. The former gives a
disappearing difference on $R$ at $f=1$. In the
latter case $f=0$ and both exterior steps must gain
$R$. As before both exterior arrays have all row
lists full. Use a same-pool pair of indices $i,j$.
The omitted name on the arrival $j$ need not now
be corrected at $T$. We verify the required
exclusion separately.
The first side gains $R,L$ beyond $B_v$, so does
not correct the omitted internal name there. The
other side gains $R$ and that omitted name: it
cannot change any other member of $U$ by $f=0$,
nor $Q$ for the same reason. Indeed the only names
possibly gained outside $U$ are $B_v,R$, since the
target reads $PR$ and static names are unchanged
off the forced exterior lists.

Now use another column in our chosen row. If $j\in I$,
compare the clean $P$ to $JK$. Its excess is three.
As before, $R$ cannot be gained, nor $Q$, and even
the omitted name would not distinguish the two
vertices since $j\notin J$. If $j\in J$, compare
the omitted $PQ$ to $JK$ instead. Its excess is
three, the two reading differences $P,R$ plus the
omission. Neither $R$ nor the omitted name can be
gained by off-column disjointness against the second
side. Neither comparison can use a loss of $P$,
since the row losses are $D_u$. The full step gives
the contradiction. This proves that every departure
at $-xK$, including the exceptional one, loses $P$
on a step.

## The mixed-step count with one exception

We have proved that $R$ at $xK$ and $P$ at $-xK$
are optional. Count retentions of those two names.
All purely exterior steps and all same-pool internal
steps in ordinary cells lose their respective names.
Only the possible exceptional $j$ is excluded, and
even on it each same-pool step loses both names.
Indeed the omitted $PQ$ on the first side loses $R$,
and we checked the other side above.

It is enough to test mixed steps retaining $P$ on
the second side only. For any $i$ and any nonexceptional
$j$, use the [two mixed-step calculations](Double-Restoration.md#each-mixed-step-keeping-the-extra-is-exact-on-the-point-lists)
on this side. Here are the details.

* On removing $j$ and adding $w\in V$, the possible
  losses if keeping $P$ are in $N_j$ and the gains
  in $G_w$. From the neighbor $-yK$ in any ordinary
  cell using $j$, reaching the same target gains $P$
  on arrival $w$, which already has $G_w$ available.
  Thus all $N_j$ must have been lost. Comparing from
  $-x(K-u+w)$ forces all $G_w$ gained.
* On removing $u\in K$ and adding $i$, compare from
  $-xT$ where arrival $i$ has gains $N_i+P$ by the new
  interval's common lists on any ordinary cell using
  $i$. Thus all $D_u$ must have been lost. Comparing
  from $-yK$ on that cell forces all $N_i$ gained.

Hence the retaining step replaces a whole natural
list by another $s$-list, and the [pairing argument](Double-Restoration.md#pairing-the-mixed-steps)
forces loss of $R$ on the corresponding first-side
step. There are at most $r$ untested mixed pairs
from removals of the exceptional $j$. The total
number of retentions is therefore at most
$$
              2qr+r+4p(q-p)\le 2qr+r+q^2<n^2
$$
since $r\ge3$. At one of the two starting vertices
the optional name changes on more than half its
incident steps. This contradicts minimization by the
[complementary modification](Single-Restoration.md#minimizing-the-sum-of-distances),
proving the result.
