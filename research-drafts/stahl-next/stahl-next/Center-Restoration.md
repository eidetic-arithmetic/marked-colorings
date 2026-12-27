# No exact pair match in a minimizing extension

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Row shortages at the center](Center-Row-Shortages.md) ·
[The outside pairs](Outside-Pairs.md)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
choose a complementary monotone extension minimizing
the sum of Hamming distances over exchanges. Suppose
$q+r=n$. On every shortest four-unit interval with
full common lists, oriented with endpoint offsets
one, **every exact match in the band**
$r\le |x\cap J|\le q-r$ **is a clean singleton**.

By the [static exclusion](Static-Exterior.md#result)
and the [outside pair theorem](Outside-Pairs.md#result)
it remains to exclude $PQ$. Suppose $xK,-xK$ match
at this pair. Keep the [notation for internal lists
and exterior changes](Outside-Pairs.md#first-and-second-exchange-notation).
The [row theorem](Center-Row-Shortages.md#result)
gives full common loss lists $D_u$ on the exterior
rows and at least one short column $v$. The
exterior changes at $xK,-xK$ in this column are
$$
           D_u\sqcup B_v+\alpha+\xi,\qquad
           D_u\sqcup B_v+\beta+\eta .
$$
Neither $L$ nor $R$ lies in any common gain list,
by the [two-set test](Matched-Exterior.md#the-state-and-its-exterior-changes)
for $LQ,RP$ since the common losses and extras
cover all present names off $U$.

For $T=K-u+v$ the new full four-unit interval
$xT,-xT$ has distinguishing names $U$ and the
four displayed extras. Its common lists and gain
extras $\lambda,\mu$ are independent of $u$ by
[alternating shortages](Alternating-Shortages.md#result).
We use the [neighbor table](Center-Row-Shortages.md#the-available-states)
at $yK,-yK$ for $y=x-i+j$ with $i,j$ in one point
pool. Keep its notation $A,B,C,D,Z,T_0$, $f,M$
and the two inequalities (1). Write $B_c$ for a
state of type $B$ deleting name $c$.

The type $D$ is impossible. Indeed $f\le1$ against
every state. The two surpluses in $D,Z$ use
different departures, and even a common erroneous
name in $D,T_0$ gives only one. The step at $D$
to exterior choice $T$ must have nonnegative excess
by (1), and odd excess since its offsets are two
and one. This would require a full step, impossible
since at offset two a full step ends at offset
minus one. Thus all neighbors in the table that
occur have offset zero or one.

## Both restorations are forced

Suppose $\lambda\ne\alpha$. Take $i,j$ in the same
pool avoiding all transfers of $\alpha,\beta,\xi,\eta$
by the new common lists. As in the
[two-step calculation](Outside-Pairs.md#a-shorter-exclusion-of-a-single-restoration),
the steps $xK,xT,yT$ have disjoint changes, in
every row $u$. Thus every intermediate on this
distance-two interval gives two full steps, and
the first step uses only changes on our path.
In particular $xK\to yK$ is full. Its $s+1$
losses include at most $s$ names of $U$, since
the first step of our path loses none there and
the second loses only $s$ names. Off $U$ the
losses must belong to $D_u+\alpha$ for **every**
$u$, hence can only use $\alpha$. Therefore $yK$
must be $B_\alpha$ by the table, with losses
$N_i+\alpha$.

If also $\mu\ne\beta$, the corresponding two
mixed steps from $xK,-xK$ removing $i,j$ and
adding $v$ would give
[excess four at distance $q-1$](Mixed-Arrival.md#an-internal-step-avoiding-the-four-names).
Hence $\mu=\beta$. The
[single-restoration count](Outside-Pairs.md#a-shorter-exclusion-of-a-single-restoration)
now gives at least $r^2+n(q-1)>n^2/2$ losses of
$\alpha$ at $xK$. Indeed there is at most one
excluded departure transferring $\xi$, and one
excluded arrival transferring $\alpha$. Elsewhere
disjointness also holds across the pools and the
known losses force all the counted steps.

For the possibly excluded departure take a same-pool
arrival avoiding transfer of $\alpha$. Then $yT$
lacks $\alpha$ in every row. Choose $u$ so that
$D_u$ avoids the at most two names off $U$ present
at $xK$ but missing at $yK$. Then all $s$ names
of $D_u$ are lost on the exterior step at $yK$.
Since the final offset is one and the initial
offset zero or one, these are all its losses. So
$yK$ already lacks $\alpha$. Thus $\alpha$ is
[optional](Single-Restoration.md#minimizing-the-sum-of-distances),
a contradiction. Interchanging sides proves
$$
                   \lambda=\alpha,\qquad \mu=\beta
$$
in every short column.

## Two single deletions

Fix any same-pool $i,j$ and any short column $v$.
At $yT,-yT$, off $U$, the names originally present
at $xK,-xK$ are present **except for $D_u$**.
Indeed the two restored names are gain extras and
cannot transfer. Of the originally absent names
both sides have $B_v$, and $\xi,\eta$ are distributed
between the sides, one copy each, allowing transfers.

First $Z$ cannot occur. Take a row avoiding $P,Q$
in $D_u$, so the old $Z$ must gain both. Against
$A,C,T_0$ and against a static omission in $B$,
both distinguish the starts and $f\le3$. This
violates the first inequality of (1), since
$3-3-1+4>2$. Against a clean singleton $B$ we
have $f=0$ and one of the two gains distinguishes
the starts, also impossible. Two $Z$ give $f<0$.

Suppose one start is $B_c$, and choose a row
avoiding $c$ in $D_u$. This side gains $c$.
Against any of $A,C,T_0$ we have $f\le1$ and
$c\in M$, impossible. Among $A,C,T_0$ alone
no two starts are possible either. Indeed each
pair gives $f\le0$, since omissions cannot coincide
on opposite internal choices. Two triples have the
same added name by orientation within one pool.
Equality $f=0$ would require both offsets zero,
whereas two $C$ give negative excess.

Thus the two old states are $B_c,B_d$. Take a row
avoiding $c,d$ in $D_u$. Each step to exterior
choice $T$ loses $D_u$, gains the deleted name
back as well as $B_v$, and can therefore gain at
most one of $\xi,\eta$. So each must get exactly
one and neither step changes anything on $U$.
In fact **neither exclusive gain transfers**.
If $\xi$ transferred at its departure $i$, choose
a same-pool $j$ avoiding transfer of $\eta$ to
violate the preceding conclusion. The same holds
on reversing sides. Thus the new common lists
are exactly $N_i,N_j$ on every same-pool cell by
comparing the two internal steps at exterior
choice $T$. Every internal index occurs, so this
identifies all lists for every row of the column.

## The two deletions differ

Suppose $c=d$. Then $f=0$. The exterior interval
at $y$ has full first steps throughout, and its row
lists are full since $E(yT,-yT)=2$ throughout the
chosen column by [the array equations](Alternating-Shortages.md#two-blocks).
In a row with $c\notin D_u$, the losses on both
sides are $D_u$ and both sides gain $c$ in the
chosen column. Hence neither can gain it elsewhere
by off-column disjointness.

If $c$ is $P$ or $Q$, the two starts are clean at
the other singleton. Take a row avoiding $P,Q$
in $D_u$. Both arrays would have to gain the mate
of $c$ in its endpoint pair $LP$ or $RQ$ in every
other column. This follows by the
[three-set test](Matched-Exterior.md#the-state-and-its-exterior-changes)
against the original endpoint containing $c$.
If $c$ is static, take a row avoiding $c,Q$ in
$D_u$. Against $IK$ the three-set is $L,Q,c$,
so both arrays must gain $L$ in every other column.
Either way there are at least two such columns,
contradicting off-column disjointness.

Thus $c\ne d$ and $f=2$. There is only one short
column. Indeed in each short column take the same
row avoiding $c,d$. Both steps are full and gain
the respective deleted names, members of $M$.
If there were a second such column, use opposite
sides in the two columns and move the second step
to another row. It must stay full by (1), since
otherwise its excess is at most $-1$ while the
first step's gain contributes two. Hence it
retains its gain. These two different gains now
give at least $1-1-1+4=3$ on the left of the
second inequality, impossible.

## Orientation and the count

All originally absent names off $U$ except $L,R$
are now on common gain lists by counting. Thus
$\xi,\eta$ are $L,R$ in some order. By the
two-set test the loss extras are $P,Q$, in the
order prescribed by $LQ,RP$. We show that
$c=\alpha$ and $d=\beta$ at every same-pool cell.

Take a column $w\ne v$, a row with $c\notin D_u$
and write $T'=K-u+w$. Compare the step from $yK$
to $yT'$ to the step from $-yK$ in column $v$ in
a different row avoiding $c,d$ in its common
losses. Such two rows can be selected in the
opposite order, first avoiding $c,d$ and then
avoiding $c$. The latter step in column $v$ gains
$d\in M$. By (1) the step from $yK$ therefore has
nonnegative excess and touches no other name in
$M$. In particular it cannot gain $c$ and makes
no change on $U$.

If $c\ne\alpha$, then $c$ is present at $xT'$
but absent at $yT'$. This uses all the room off
the two internal lists on the step between these
vertices. Thus the step from $yK$ to $yT'$ would
have to lose all $s+1$ names of $D_u+\alpha$,
impossible. This proves $c=\alpha$ and likewise
$d=\beta$.

Now we have exactly the hypotheses of the
[mixed-step count](Double-Restoration.md#each-mixed-step-keeping-the-extra-is-exact-on-the-point-lists).
Indeed on both sides all internal steps within a
pool drop the corresponding extra and change the
natural lists. At those neighbors the available
gains on adding $v$ include $B_v+\xi$ or $B_v+\eta$
respectively. At every other column $w$ they
include $B_w$. To see this, repeat the preceding
comparison in any row, since $c,d$ now avoid all
$D_u$. At $yK$ the changes off $U$ differ by at
most one name from $D_u\sqcup B_w$, since the
deletion $c=\alpha$ has already been made. By
nonnegative excess they contain the whole set.
The second side is identical with $d=\beta$.

Consequently each mixed step retaining its loss
extra exchanges whole $s$-lists, forcing a loss
on the paired mixed step across the two sides by
[the exterior pairing](Double-Restoration.md#pairing-the-mixed-steps).
Each extra is optional. The number of retentions
in total is at most $2qr+4p(q-p)<n^2$, contradicting
minimality as claimed.
