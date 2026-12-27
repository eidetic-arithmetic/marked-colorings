# Every exact match has full exterior lists

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Singleton rows](Singleton-Row-Shortages.md) ·
[Propagation of full lists](Matched-Exterior.md#propagation)

## Result

Take a complementary monotone extension minimizing
the sum of Hamming distances on exchanges in the
[actual marked setting](Opposite-Slices.md#two-distances).
Suppose $q+r=n$. On every shortest four-unit interval
with full common lists oriented with endpoint offsets
one, **every exact match in the central band is a
clean singleton with all its exterior lists full**.
In particular the two exterior arrays at matches
of the same singleton agree in the same order at
distance at most two, by [propagation](Matched-Exterior.md#propagation).

Let $xK,-xK$ be a match. By the [row theorem](Singleton-Row-Shortages.md#result)
it is a singleton, say $a\in LP$, with full common
loss lists $D_u$ on $u\in K$. Write $a'$ for the
other member of $LP$. Every gain list must hit
$RQ$ by the [three-set test](Matched-Exterior.md#the-state-and-its-exterior-changes)
in a row avoiding $a$. Thus the gains at the two
starts use $R,Q$ respectively in every column,
up to orientation. Indeed if one of these names
occurred on both sides, it could occur in a single
common column only. Both sides would need the
other name in every remaining column, contrary to
off-column disjointness since $r\ge3$.

Suppose a column $v$ is short. At this column
the two gain lists are
$$
                   G_v+R+\xi,\qquad G_v+Q+\eta ,
$$
with $|G_v|=s-1$ and $R,Q,\xi,\eta$ all distinct.
There are **at least two** short columns. Indeed
if there are $d$, the common lists cover $sr-d$
of the $sr+2$ absent names off the internal lists
$U$. The four exclusive names displayed above
are outside all these lists, so $d+2\ge4$.

For $T=K-u+v$ say this exterior cell is active
when the column is short. Then $xT,-xT$ have
a shortest four-unit interval with full lists,
endpoint offsets one and distinguishing names
$U$ and the four exclusive names above. Its
common lists and two loss extras are independent
of $u$ by [alternating shortages](Alternating-Shortages.md#result).

At $yK,-yK$ for $y=x-i+j$ within one point
pool we use the [singleton neighbor table](Singleton-Row-Shortages.md#the-states-on-an-internal-step),
**including** the additional possibility noted
just after that table
$$
       D:\quad PQ\text{ with a surplus on the departure},
             \quad a=P,\quad z=2 .
$$
Indeed the exclusion there used a full column.
Write $f=E(yK,-yK)$ and $M$ for their distinguishing
names. Use the [two comparisons (1)](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
At $f=0$ both offsets must be one, by the full
steps to $yT,-yT$ which have offset zero. Also
$f\le3$. For $f=4$ the new shortest four-unit
interval at $yK,-yK$ has a shortage restoring
zero at $xK,-xK$. Thus [alternating shortages](Alternating-Shortages.md#result)
gives full exterior lists at the match, already
a contradiction.

## One exclusive name on each side is removed

Fix a short column and use either side as the
first one. Denote its gains by $G_v+b+c$ with
$b$ the repeated member of $RQ$ and $c$ the
other exclusive gain. Suppose the new loss extra
on this side is neither $b$ nor $c$, so it belongs
to $U$. A departure $i$ can transfer $b$ or $c$
to the other side only if the corresponding name
is on its new common list. At most two departures
are excluded in this way.

For any remaining $i$ and **any** internal arrival
$j$, even across pools, the steps $xK,xT,yT$
have disjoint changes. Indeed neither $b$ nor $c$
is lost and all the common exterior lists keep
their values on the internal step. Therefore
every path through their distance-two interval
is full, including the steps from $xK$ removing
$i$ or $u$ and adding $j$.

For each $j$ take a same-pool $i$ avoiding the
two departure exclusions, possible since each
pool has at least three departures. We claim the full step to $yK$
gains $b$. It has $s+1$ gains of which at most
$s$ belong to $U$, by the path through $xT$.
Thus it adds some residual name at offset one,
among $G_v+b+c$. At a clean pair $B$ this
requires $b$, since the other member of $RQ$
is excluded. The triple $J_0$ needs $Q$ and
either $L$ or $R$. Since only $b$ is available
in $RQ$, this too requires $b$.

The last possibility is $S$ with a surplus,
which drops $a$ to add a different singleton.
Take a row $u$ with $a\notin D_u$. Then $yT$
has $a$ and all $s+1$ names of $G_v+b+c$.
At most one of the latter is at $yK$ and $a$
is missing there. But the step to $yT$ can
gain at most $s$ names by its final offset zero.
This proves the claim.

Every internal arrival thus has $b$ on its
complete gain list, and so does every exterior
arrival. All arrivals admit a step gaining $b$,
so $b$ is optional. Among the steps adding an
internal point, at least $(n-2)q$ gain $b$ by
disjointness, in addition to the $r^2$ purely
exterior steps. This exceeds $n^2/2$ since
$q\ge2r-1\ge5$. The complement of the
[modification test](Single-Restoration.md#minimizing-the-sum-of-distances)
contradicts minimality.

Consequently the new loss extra on each side is
one of its two exclusive gains. Call the remaining
gain on that side its survivor. The removed names
are absent on both sides after every internal step.
The survivors can transfer between sides only via
the new common lists.

## A cell for two columns at once

Choose short columns $v,w$, taking $a'\notin G_v$.
Choose $i,j$ in $J$ avoiding transfers of survivors
in **both** columns. In each column only one departure
and one arrival can transfer a survivor, so this
is possible. For both columns use exterior rows
avoiding $a$ in $D_u$. Two such different rows
are available.

Thus in each column the new values at $yT,-yT$
off $U$ are the original match with losses $D_u$,
common gains of size $s-1$ and just one survivor
added on the respective side. In particular both
vertices retain $a$, and each has the reference
number of names in $U$.

In column $v$ the gains already include all of
$G_v$, since none of the three absent residual
names is on it. At most one further gain is
available on either step by the final offset zero.
The type $Z$ is excluded since it needs both
$a$ and the survivor. With $i,j\in J$, the type
$S$ requires $a=P$ and $k=L$, and $J_0$ requires
$a=P$ and the triple $RPQ$, by [leaf orientation](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces).

We need only the following controls on what
happens inside $U$. A state with a surplus must
lose a name of $U$, and one with an omission
must gain a name of $U$, by the reference counts.
There is no need to identify these names.

### A clean pair at a start

At a clean pair $B$ the old additional name
$k$ lies in $RQ$. In either column, if this step
keeps $k$, its survivor is $k$ since neither
$R$ nor $Q$ belongs to a common gain list.
Off $U$ its changes are then exactly the common
losses and gains. Its excess is $-1$ unless it
exchanges a pair of names on $U$. Such an exchange
would touch $M$, because all members of $U$ except
possibly one distinguish the starts, the other
side having at most one error. If both starts
are clean all of $U$ lies in $M$, and such an
exchange would touch it twice. Thus

* when $f\le1$ every step at $B$ must lose $k$,
  since the excess is nonnegative and the step
  avoids $M$ by (1),
* when $f=2$ and both starts are clean, keeping
  $k$ requires excess $-1$, since two changes
  in $M$ violate (1).

### The surviving types

First suppose $a=L$. Only $A,B,H$ remain.
Two $A$, or $H$ against $A,H$, give nonpositive
$f$, with equality only for two offsets zero,
impossible. Against $A,H$ a clean pair $B$ gives
$f\le1$ and must lose $k\in M$, impossible.
So both starts are $B$.

Now suppose $a=P$. If one start is $A$, then
against $A,C,D$ the excess is nonpositive with
a wrong offset at equality. Against $B$ we have
$f=1$ and $k\in M$. Against $S,J_0$ we have
$f=1$ with a disappearing difference, since the
first must restore $a$ and the second must lose
at least one of $R,Q$. Indeed only one survivor
is present on either side at each new vertex.

Neither $C$ nor $D$ can occur. To check this,
recall that $f$ is the reading distance less one
for each internal name erroneous at just one
start. Against another of $C,D$ we have $f\le0$
with wrong offsets. Against $B$ the only nonnegative
possibility has $k=R$, $f=1$ and $k\in M$. Against
$J_0$ a common erroneous name is necessary. Then
$f=1$ and all of $U$ lies in $M$, yet the step at
$C$ or $D$ must change a member of $U$. Finally
against $S$ the excess is one or three. At one
the restoration of $a\in M$ is impossible. At
three the erroneous name is common, so all of $U$
lies in $M$. The step at $S$ restores $a$ and
loses a name of $U$. These two changes in $M$
violate (1) even at $f=3$.

We are left with $B,S,J_0$. Two $S$ or two $J_0$
are impossible, since equal readings with two
different surplus names or two different omitted
names give negative $f$. Two $B$ must have different
$k$ by the [exact pair exclusion](Center-Restoration.md#result).
Thus in both cases of $a$ the full list of
possibilities up to order is
$$
\begin{array}{c|c}
        f & \text{types}\\ \hline
        0 & B,J_0\\
        2 & B,B\ ;\ B,S\ ;\ J_0,S .
\end{array}
$$
For $J_0,S$ a common erroneous name would give
$f=4$, excluded earlier.

## Comparing the two columns

Use $v,w$ in different rows avoiding $a$.

* At $B,J_0$ the two states share $k$. In both
  columns the step at $B$ loses $k$ as proved
  above. The step at $J_0$ must lose one of $R,Q$,
  and only $k$ avoids $M$. The common loss is
  impossible by the off-row comparison at $f=0$.
* At $J_0,S$ use the step at $J_0$ in column $v$
  and that at $S$ in column $w$. The first loses
  a member of $RQ$, and the second restores $a$.
  These are distinct members of $M$.
* At $B,S$ the step at $S$ in column $w$ restores
  $a\in M$. The step at $B$ in column $v$ either
  has excess $-1$, loses $k\in M$, or exchanges
  names on $U$ and so touches a member of $M$
  different from $a$.
* At $B,B$ each step has excess $-1$ or loses its
  own $k\in M$. The two $k$ are distinct.

In each of the last three cases the lower bound
in the off-row inequality (1) is at least
$1-1-1+4=3$. Indeed each step supplies either
a separate name of $M$ or two extra units from
its excess $-1$. This proves that a short column
is impossible and completes the proof.
