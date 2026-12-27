# A single restoration forces an optional label of large degree

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Mixed arrivals](Mixed-Arrival.md) ·
[Exterior comparison](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)

## Result

In the [setting of mixed arrivals](Mixed-Arrival.md#result),
suppose just one of the two restorations occurs. Say
$\mu=\beta$ and $\lambda\ne\alpha$, with $\alpha=L$
after interchanging the roles of the original endpoints.
Then

1. $\lambda=\eta$ and all common point lists of the
   four-unit interval $xT,-xT$ are **the original
   natural lists**.
2. At $xK$ every step arriving in the internal block
   loses $L$, regardless of the departure. Every step
   adding $v$ loses $L$ as well. In particular $L$ is
   optional at $xK$, and changes on at least $n(q+1)$
   incident steps.

Consequently a monotone complementary extension minimizing
the sum of all exchange distances cannot have this case.
The conclusions up to this consequence use no optimality
of the extension.

## The available gains

Use the notation of [mixed arrivals](Mixed-Arrival.md#result).
Write $y=x-i+j$. In the local argument take $i,j$ in
the same point pool. In particular $yK,-yK$ have the
[neighbor states](Mixed-Arrival.md#two-restorations-require-different-singletons)
of a clean pair $LR$, a clean singleton in it, or
the empty set or a singleton in it with a surplus on
the departing list.

On making the exterior step from $yK$ or $-yK$ to $T$
the $s$ names of $D_u$ are lost, and the $s-1$ of $B_v$
gained. Indeed all these names are static for the two
four-unit intervals and the steps in the internal
direction keep their values. Neither $P$ nor $Q$
can be in $B_v$ by the [two-set test](Matched-Exterior.md#full-exterior-lists),
since both $L,R$ can be lost. The new offsets are one,
so these are all the losses and there are either two
further gains (starting at offset zero) or one further
gain (starting at offset one). In particular the
exterior step **retains every member of $LR$ present**.

Thus on a side where the new vertex contains $LR$ and
one of $\xi,\eta$, the old state must be clean. With
a surplus it would already need more gains than allowed.
No new vertex can contain $LR$ and **both** $\xi,\eta$.

When both old states are clean, let $f=E(yK,-yK)$.
Every internal list name distinguishes the old states.
By [the remaining-distance test](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor),
an exterior step at $f\le1$ cannot change any such
distinguishing name. At $f=2$ it can change at most
one.

## A common list cannot transfer $\xi$

Apart from the internal names $U$, the new four-unit
endpoints $xT,-xT$ differ on
$$
                         L,\ \beta,\ \xi,\ \eta .
$$
Of these $xT$ has $\beta,\xi$, and $-xT$ has $L,\eta$.
Here $\beta$ is already a gain extra at $-xT$, so lies
on no common list. If $\xi$ were on a common list, use
its departure $i$ with an arrival $j$ avoiding transfers
of $L,\eta$. Such a choice in the same pool is possible.
Then $-yT$ would contain $LR$ and both new gains
$\xi,\eta$, impossible. Indeed $\beta$ is restored,
and $R$ if different from $\beta$ has stayed on both
sides since $D_u$ avoids it.

Call a column $j$ ordinary in this proof when it
transfers neither $L$ nor $\eta$. At most two columns
are excluded, so each pool has an ordinary column.

## Why the gain extra cannot be an internal name

At an ordinary column and any same-pool departure
the [two-step argument](Mixed-Arrival.md#an-internal-step-avoiding-the-four-names)
gives $yK$ clean at $R$. At $-yT$ we have $LR$ and
$\eta$, so $-yK$ too is clean by the available gains.
If $\lambda$ belongs to $U$, we claim $-yK$ reads
$L$. Indeed the step from $xT$ changes $2s+1$
names of $U$, whereas $yK$ differs from $xK$ on
just the natural lists of $i,j$ in $U$. Thus some
name of $U$ changes on $yK\to yT$. This requires
$f=2$, proving the claim.

Under this assumption $-yK\to-yT$ gains $R,\eta$
beyond $B_v$. Thus it makes no change in $U$, and
the two new common lists of this cell must be
$N_i,N_j$, by comparing the step $-xT\to-yT$.
The loss and gain directions separate the two lists.
In particular all common lists in the new interval
are natural except possibly those on the at most
two excluded columns.

Suppose a column transfers $L$. Choose any same-pool
departure. This column cannot also transfer $\eta$,
since $yT$ would contain $LR$ and both gains. Hence
$yT$ contains $LR$ and $\xi$, forcing $yK$ clean.
The known complete losses $N_i+L$ at $xK$ imply
that $yK$ either stays at $LR$ or drops $L$ to read
$R$. At $-yT$ the name $L$ is absent, so it was absent
at $-yK$ as well. But $-yK$ neighbors the clean $L$
from an ordinary column at this same departure, so
cannot read clean $R$. It can only read $R$ or
$\varnothing$ with a surplus. Against $LR$ the first
of these gives $f=0$ at offset one, impossible since
the exterior step to offset one would have to be full.
Against clean $R$ the first gives negative excess.
In the empty case $f\le1$ and $R$ distinguishes the
starts, yet is present at both new vertices, impossible
by the remaining-distance test.

Thus only $\eta$ can have moved onto a common list.
It must do so under $\lambda\in U$, by counting the
$2sq$ names needed on the common lists. At its column
$j$ the common list is consequently
$$
                           N_j-\lambda+\eta .
$$
It accounts for the sole missing name of $U$ since
all other lists are natural. Again $yK$ reads clean
$R$: the two-step argument still applies since
$\eta$ is absent from the changes $xK\to xT$.
At $-yT$ both $L,R$ are present. The old $-yK$
cannot read clean $R$ by adjacency to a clean $L$
in an ordinary column. A surplus at $R$ gives
negative excess against $yK$, and any other surplus
would require gaining $R$ at $f\le1$.

Thus $-yK$ is clean at $LR$ or $L$. On the exterior
step to $-yT$ it gains $\lambda$: this name is absent
at $-yK$ but still present at $-yT$ because the
new loss list omits it. Against $LR$ this contradicts
$f=1$, and against $L$ it is a second change on
distinguishing names in addition to $R$, impossible
even for $f=2$. This excludes $\lambda\in U$.

## All steps with an internal arrival

The only possible remaining gain extra at $xT$ is
$\lambda=\eta$. Neither $\eta$ nor $\beta$ is on a
common list. A transfer of $L$ would now give $LR$
and both gains at $yT$. With $\xi$ also excluded,
the common lists use precisely $U$.

For each same-pool choice, $yK$ reads clean $R$ and
$yT$ gains $\xi,\eta$ beyond $B_v$ from $yK$. Thus
there is no internal list change on the exterior step,
so the new common lists at the cell are $N_i,N_j$.
Both pools supply such steps at every index. Hence
all new common lists are the original ones, and
each $i$ at $xK$ has the complete loss set $N_i+L$.

For **any** internal departure $i$ and internal
arrival $j$, including different pools, the two steps
$xK,xT,yT$ have disjoint changes
$$
               D_u\sqcup B_v+L+\xi,\qquad
               N_i\sqcup N_j+\eta .
$$
All first steps on this distance-two interval are
therefore full. They include the internal exchange
and the two mixed exchanges $i\to v$ and $u\to j$.
Each loses $L$ by the known loss lists, including
$D_u+L$ at exterior departure $u$.

In fact $\beta=R$. At any same-pool step $yK$ reads
$R$, of excess three from $IK$. Its distance to $IK$
increases by one on going to $yT$, still below $q$.
The full step must therefore hit the distinguishing
names. It loses $D_u$ avoiding $R$ and gains
$B_v+\xi+\eta$ avoiding $L$. Thus $P$ is gained.
It occurs on the initial exterior arrays at $xK,-xK$,
so $R$ cannot belong to any of their common loss lists
by the [two-set test](Matched-Exterior.md#the-state-and-its-exterior-changes).
Hence $R=\beta$.

This permits every exterior row $u'$ in place of $u$.
In this same column $v$, the [mixed-arrival result](Mixed-Arrival.md#result)
forces the same orientation at every row. Indeed
a single restoration in the opposite orientation would
force a full mixed step removing some internal point
on the opposite side and adding $v$. Together with a
full mixed step already proved at $xK$ it gives the
forbidden excess four at distance $q-1$. If both
restorations occur, take a same-pool step avoiding
the four names at the new cell. From $yK$ at clean
$R$ its full exterior step gains $L$ there. But
the full exterior step in the original row has
gain list $B_v+\xi+\eta$, excluding $L$, with the
same arrival $v$. Thus all rows give the same
single restoration and all the conclusions proved
above, completing the count.

## Minimizing the sum of distances

Every departure at $xK$ has some step losing $L$.
Hence every immediate subset of $xK$ omits $L$,
so the value of $L$ there can be changed to absent,
with the complementary change at $(xK)^c$, preserving
monotonicity and complementation. The data on the
$(n-1)$-sets, including any added stars, are unchanged.
At each of these two vertices the name changed on
at least $n(q+1)>n^2/2$ incident steps before the
modification, since $r<n/2$ and $q=n-r$.
The modification strictly reduces the sum of Hamming
distances over all edges. Thus in any minimizing
extension the single restoration is impossible.
