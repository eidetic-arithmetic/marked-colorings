# The center pair also requires full exterior rows

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Exterior comparisons](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor) ·
[Matched exteriors](Matched-Exterior.md)

## Result

Under the [pair row hypotheses](Pair-Row-Shortages.md#result),
the conclusion holds for **all** exactly matched pairs.
In particular an exact match at $PQ$ requires full
exterior row lists and at least one short column.
There is no assumption of optimality.

Only $PQ$ remains. Suppose it has a short exterior
row. As in the [row count](Pair-Row-Shortages.md#a-name-kept-throughout-the-exterior-first-steps),
one name $h\in PQ$ is never lost on an exterior
step at $xK,-xK$, and there are at least three short
rows. The columns have equal gains on both sides,
the disjoint lists $G_v$ of size $s$. For every
$T=K-u+v$ with $u$ a short row, call the cell active.
The new interval $xT,-xT$ is a full shortest
four-unit interval by [alternating shortages](Alternating-Shortages.md#result).

Take any $y=x-i+j$ with $i,j$ in one internal pool.
In every active cell, $yT,-yT$ have offset one,
and a name agreeing at the new endpoints $xT,-xT$
cannot change on going to them. Consequently

* both contain $h$,
* among the names off the internal lists absent at
  $xK,-xK$, both contain precisely $G_v$.

## The available states

Let $U$ be the union of the internal lists. For a
choice $y$ the reference values on $U$ are point
membership in $y$, and off $U$ they are the values at
$xK,-xK$. Use the same convention for $-y$. Relative
to these reference values the possibilities at
$yK,-yK$ are as follows, with the last column giving
the offset.
$$
\begin{array}{c|l|r}
 A & \text{no change} & 1\\
 B & \text{delete one present name off } U &0\\
 C & \text{omit one internal name}&0\\
 D & \text{one internal surplus}&2\\
 Z & \text{delete }P,Q\text{ and keep a surplus on the departure}&0\\
 T_0 & \text{gain }L\text{ or }R\text{ and omit on the arrival}&1
\end{array}
$$
Here $B$ includes both a clean singleton and $PQ$
with a static omission. The table follows by the
[band tests](Static-Exterior.md#result). Indeed
a change of two reading bits requires a moving
error, an empty reading requires a surplus by
loss capacity, and a triple requires an omission
on the arrival. Without a reading change a gain
outside both moving lists is impossible by gain
capacity.

Write $f=E(yK,-yK)\ge0$ and let $M$ be the names
differing at these two old states. To compute $f$,
count the differences off $U$ and subtract one for
each name of $U$ erroneous at just one state.
For changes $F,G$ on steps to active cells from
these two states respectively, write $e_F,e_G$
for the step excesses. Recall the [two comparisons](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)
$$
\begin{aligned}
  3-f-e_F+2|F\cap M|&\le2,\\
  3-f-e_F-e_G+2\bigl(|F\cap G|+|(F\triangle G)\cap M|\bigr)&\le2.
\end{aligned}                                                     \tag{1}
$$
Use different rows and columns in the second.
In particular $f\le1$ requires the old differences
to persist. When $f=0$ both old offsets must be zero
since the steps are full.

## A triple at a neighbor

Suppose one side has $T_0$, with new name $k$.
Another $T_0$ on the opposite side would have the
same $k$ by the [orientation of the omissions](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces)
since both arrivals belong to the same pool. The
two omitted names are different, giving $f<0$.
Against any other state the name $k$ distinguishes
the starts but is absent on both sides in every
active cell outside its at most one gain column.
Thus $f\ge2$. Against $A,B,C,D$ we have $f\le1$.
The sole remaining possibility is $Z$ with a
surplus of the same name as the omission, giving
$f=3$.

Choose two active cells off each other's row and
column, avoiding the gain column of $k$. The triple
side loses $k$, and the empty side gains $h$.
Both distinguish the old states. The triple side's
step has even excess and therefore at most zero.
The second comparison in (1) gives at least
$3-3-0-1+4=3$ on the left, impossible.

## Counting gains

Without a triple, $D$ gives $f\le0$ against every
possible state. Indeed against $Z$ the two surpluses
use different departures. This excludes $D$ by
its offset. Apart from $D,T_0$ only $A$ has
nonzero offset. Against $A$ the only remaining
possibilities with positive $f$ are $B$ or $Z$,
both giving $f=1$. Against $Z$ the difference at
$h$ cannot persist. Against $B$ the step from $B$
is full since its excess is nonnegative by (1) and
odd by offsets. Thus it needs $s+1$ gains. Only
$G_v$ can be gained off $M$, a contradiction.

Both old offsets are now zero. For clarity the
possible nonnegative excesses for the remaining
choices are
$$
\begin{array}{c|ccc}
 & B & C & Z\\ \hline
 B & 0,2 & 0 & 0,2\\
 C & & - & 0,2\\
 Z & & & -
\end{array}
$$
A dash indicates negative excess. Each step gains
all $s$ names of $G_v$. At $f=0$ there is only
**one** further name available for a gain off $M$,
the same name at every active cell and on both sides.
At $f=2$ there is **none**. Indeed an additional gain
off $M$ must be absent on both sides, either an
internal name omitted on one side and naturally
absent on the other, or a name deleted off $U$
on both sides. For $B,B$ and $B,Z$ this happens
only for a common deletion, with $f=0$. For $B,C$
it is the omission. For $C,Z$ this is the omission
unless it equals the surplus, in which case $f=2$.

At $f=0$ both full steps would have to gain this
one additional name, contradicting the second
inequality in (1). At $f=2$ a full step must hit
$M$ and has excess one, while a nonfull step has
odd excess at most $-1$. Two full steps from
opposite sides in different rows and columns
would need **different** gains in $M$, since each
such name is absent on just one side. They give at
least $1-1-1+4=3$ in (1). With just one full step
the lower bound is $1-1+1+2=3$, and with neither
it is $1+1+1=3$. This final contradiction rules
out a short row. The [full-array exclusion](Matched-Exterior.md#full-exterior-lists)
now requires a short column.
