# No exact match at LR in a minimizing extension

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Single restoration](Single-Restoration.md) ·
[Mixed arrivals](Mixed-Arrival.md)

## Result

Use the [actual marked setting](Opposite-Slices.md#two-distances)
and choose any complementary monotone extension minimizing
the sum of the exchange distances. Suppose its first
thresholds satisfy $q+r=n$. On **every** shortest
four-unit interval with full common lists, oriented
with offsets one, there is no exact match of $LR$
in the [central band](Matched-Exterior.md#result).

We prove the remaining case without an optimality
assumption until the last paragraph. The mechanism
is to count steps keeping a particular optional name
at each of two vertices. Every mixed step keeping
the name on one side forces the loss of the other
name on a corresponding step on the opposite side.

## The double restoration

Suppose $xK,-xK$ both read $LR$ cleanly. Use the
[restoration test](Mixed-Arrival.md#result). A single
restoration already gives a [strict improvement](Single-Restoration.md#minimizing-the-sum-of-distances).
So suppose both restorations occur. There is a unique
short exterior column $v$. The $r-1$ ordinary exterior
columns have common gains $B_w$ of size $s$ and the
short column has common gains $B_v$ of size $s-1$.
Their union covers $sr-1$ of the $sr+1$ absent names
off the internal lists. Neither $P$ nor $Q$ can be
in this union by the [two-set test](Matched-Exterior.md#full-exterior-lists),
since the loss lists cover all present names off the
internal lists. Thus $P,Q$ are the exclusive gains at
$v$. The same test requires the two loss extras to be
$L,R$. Switch sides if necessary so the losses and
gains from $xK,-xK$ are
$$
\begin{array}{c|c|c|c}
        &\text{departing }u\in K&\text{adding }v&\text{adding }w\in V-v\\ \hline
 xK     &D_u+L&B_v+P&B_w\\
 -xK    &D_u+R&B_v+Q&B_w .
\end{array}
$$
In particular **every** row avoids $L,R$ in $D_u$.
Use both restorations in every row, since otherwise
we already have the strict improvement.

For $T=K-u+v$ the shortest four-unit interval
$xT,-xT$ has full lists with gain extras $L,R$
respectively. We claim its common lists are precisely
the original internal lists $N_i$. Indeed $P,Q$
cannot transfer via a common list. Otherwise choose
a same-pool step $y=x-i+j$ transferring one of
$P,Q$ and avoiding the transfer of the other.
One of $yT,-yT$ then contains both $P,Q$ as well
as both restored names $L,R$, impossible by
[the available gains](Single-Restoration.md#the-available-gains)
or the same calculation directly. At $yK,-yK$ the
only states possible are clean $LR$, a clean singleton
in it, or an empty reading or singleton with surplus
on the departure. On the step to $T$ the gains already
include the $s-1$ names of $B_v$. None of these
states can reach all four residual names within
the remaining capacity.

Thus **every same-pool step** avoids the four names
on its new common lists. By [the double-restoration calculation](Mixed-Arrival.md#two-restorations-require-different-singletons)
$yK,-yK$ are clean with different singleton readings
$L,R$ in some order. At $yT,-yT$ the residual readings
are $LRP,LRQ$ respectively. The steps to them already
lose $D_u$ and gain $B_v$ and two residual names,
so all internal list values are unchanged. Consequently
the common lists for the cell $i,j$ must be $N_i,N_j$,
by separating losses and gains on $xT\to yT$.
Every index occurs in such a cell, proving the claim.

## The orientation and the other columns

For a same-pool step consider the exterior interval
$yK,yV$. It has excess one since $yK,-yK$ differ on
all internal lists and $L,R$. For $w\in V-v$ write
$T'=K-u+w$. Let $F$ be the changes from $yK$ to
$yT'$ and $e$ its step excess. From $-yK$ take the
step in column $v$ in any other row, with changes $G$.
This is full and gains the member of $LR$ present
at $yK$. Write $M$ for the distinguishing names of
$yK,-yK$. By the [off-row comparison](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor),
$$
             1-e-1+2\big(|F\cap G|+|(F\triangle G)\cap M|\big)\le2 .
$$
The gain in $M$ on the second step contributes two
regardless of the first step. Therefore $e\ge0$ and
$F$ touches no other name in $M$. In particular it
avoids the internal lists and cannot gain the other
member of $LR$.

If $yK$ read $L$, then $yT'$ lacks $R$ while $xT'$
contains it. The step $xT'\to yT'$ already changes
the two natural internal lists. Thus off these lists
the sole difference is $R$. This would require the
loss of $L$ and all of $D_u$ from $yK$, impossible
at offset zero. We have proved
$$
                       yK:\ R,\qquad -yK:\ L .
$$
Now $xT',yT'$ have the same $R$ and spend at most
one change off the internal lists. Hence $F$ differs
in at most one name from $D_u\sqcup B_w$. Since
$e\ge0$, it contains this whole set. By reversing
sides the analogous inclusion holds at $-yK$.
In particular, at $yK$ the available gain list for
each exterior arrival $w$ contains
$$
                G_w=B_w\quad(w\ne v),\qquad G_v=B_v+P .
$$
Here the arrival $v$ uses the calculation in the
preceding section.

## Each mixed step keeping the extra is exact on the point lists

We work at $xK$. The complete loss lists on internal
departures are $N_i+L$ and the complete gain lists on
internal arrivals are $N_j$, by the full same-pool
steps just established. The exterior losses and gains
are $D_u+L$ and $G_w$. We use that every step's
losses and gains are subsets of the [available lists](Signed-Intervals.md#separation-by-the-departing-and-arriving-points),
with equality on a side using the full capacity.
Suppose a mixed step keeps $L$.

### Removing an internal point $i$ and adding $w\in V$

At the resulting vertex $Z$ the losses from $xK$ are
$A\subseteq N_i$, the gains $B\subseteq G_w$.
Take a same-pool arrival $j$ and $y=x-i+j$.
Going to $Z$ from $yK$ instead removes $j$ and adds
$w$. Its gains include $L$ as well as $N_i\setminus A$
and $B$. But the available gain list already contains
the $s$ names $G_w$ and has capacity $s+1$. Hence
$A=N_i$. To see that $B=G_w$, start instead from
$x(K-u+w)$ with any $u\in K$. The step to $Z$ loses
all of $N_i$ and any name in $G_w\setminus B$.
Its loss capacity at offset zero is only $s$.

### Removing $u\in K$ and adding an internal point $j$

Write $A\subseteq D_u$, $B\subseteq N_j$ for the
losses and gains at the resulting $Z$. From $xT$
with $T=K-u+v$, the step to $Z$ gains $L$ and
$D_u\setminus A$ as well as $B$. The available gains
on adding $j$ there are precisely $N_j+L$ by the
new four-unit interval, so $A=D_u$. From $yK$,
using $y=x-i+j$ with a same-pool departure $i$, the
step to $Z$ must lose $D_u$ as well as $N_j\setminus B$.
Again the capacity is $s$, so $B=N_j$.

## Pairing the mixed steps

For a mixed step retaining $L$ the two vertices
$Z,-xK$ are at distance $q$ with excess zero.
Indeed they differ on all but one original internal
list and on one new $s$-list by the preceding section.
The interval $-xK,Z^c$ is therefore a shortest
three-unit interval and all its first steps are full.

* For $Z=xK-i+w$, the common points of $Z,-xK$
  include all of $K$, and $i$ is outside both.
  Thus every step at $-xK$ removing $u\in K$ and
  adding $i$ is full.
* For $Z=xK-u+j$, the common points include $j$,
  and all of $V$ is outside both. Thus every step
  at $-xK$ removing $j$ and adding $w\in V$ is full.

Each of these steps loses $R$ by its complete loss
list. Pair the mixed steps on the two sides by
reversing the internal point's role and matching
$K$ bijectively to $V$. Among the $2qr$ pairs
at most $2qr$ steps in total keep the designated
name, $L$ on the first side or $R$ on the second.

Every purely exterior step and every same-pool
internal step loses the designated name. Writing
$p=|x\cap J|$, there are $2p(q-p)$ other internal
steps on each side. Thus across the two vertices
at most
$$
                  2qr+4p(q-p)\le2qr+q^2<n^2
$$
steps keep the designated name. At one vertex,
strictly more than half its $n^2$ incident steps
lose that name. Every departure loses it on some
step, so it is optional there. The [complementary
modification](Single-Restoration.md#minimizing-the-sum-of-distances)
strictly improves the sum of edge distances.
This completes the proof.
