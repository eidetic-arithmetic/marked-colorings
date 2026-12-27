# Every noncentral matched pair uses an outside residual name

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Crossed lists](Repeated-Pair.md) ·
[Direction of the shortage](Pair-Row-Shortages.md)

## Result

Use the same assumptions as in [repeated pairs](Repeated-Pair.md#result).
If $xK,-xK$ give an exact match of a pair $H\ne PQ$,
at least one residual name outside $H$ is gained in
some exterior first step. Consequently two matches
of the same such pair have **distance at least $r$**
by the [crossed-list test](Repeated-Pair.md#what-a-second-match-forces).

Assume neither outside name is gained. Keep the
notation of that test. All rows are full, and we
have at least three active columns by its counting
argument. For an active cell $T=K-u+v$ the changes at
$xK,-xK$ are
$$
        D_u\sqcup B_v+\alpha+\xi_v,\qquad
        D_u\sqcup B_v+\beta+\eta_v,
$$
where $\alpha,\beta$ are loss extras. Each member
of $H$ belongs to one of these two loss extras or
a common loss list. Choose a row $u$ avoiding both
members of $H$ in $D_u$, possible since $r\ge3$.

## Fixing an internal neighbor

Fix one active column temporarily. At $xT,-xT$ there
is a shortest four-unit interval with full lists.
For an internal step to $y=x-i+j$ and the corresponding
step to $-y=-x-j+i$, the transfer of a name from one
side to the other requires it to be on a common list
of $i$ or $j$ as in [the transfer argument](Static-Exterior.md#the-side-carrying-the-corrected-name).
A name common at the two starts cannot change.
Choose $i,j$ in the same pool avoiding all such
transfers of the two members of $H$. Indeed at most
two indices are excluded and each part of each pool
has size at least three. The neighbor stays in the
band.

Now allow any active column, including the chosen one.
At both $yT,-yT$ the offset is one and both residual
names outside $H$ are absent, since they are absent at
$xT,-xT$. At $yK,-yK$ the possible states from a clean
$H$ are as follows before using this new information.

* Clean $H$ or a clean singleton in $H$.
* An empty reading or a singleton in $H$ with a surplus
  on the departure.
* An erroneous pair $PQ$ or an erroneous triple with
  a moving mark, containing a residual name outside $H$.

Indeed an error must mark the step since $H\ne PQ$
cannot itself have an error. An erroneous singleton
outside $H$ would differ on three reading bits.
A surplus on $PQ$ would require gaining all $s$
arriving names and a residual name, above capacity.

In particular every possible state here has offset
zero or one. Since the new offset at $T$ is one,
the exterior step from each of $yK,-yK$ loses at most
$s$ names. But each loses $D_u$ in full. Its names
are outside the internal lists and the four residual
names, so are still present at $yK,-yK$, and absent
at $xT,-xT$ and thus also at $yT,-yT$. This excludes
the third alternative, since the outside residual
name would be a further loss.

## A clean singleton and its opposite

Write $H=ab$. Suppose $yK$ reads $a$ cleanly,
interchanging sides or the two names if needed.
We use the [exterior calculation at an intermediate](Repeated-Pair.md#an-intermediate-at-distance-two).
In the chosen row every active step from $yK$ is full
and must gain $b$ or an internal name. This follows
by comparing to the original endpoint whose reading
does not include $a$. Put $f=E(yK,-yK)$.

If both ends are clean, the rest of that calculation
applies directly. For $f=1$ the missing $b$ cannot
change. For $f=0$ it would be gained from both sides
in every active column. For $f=2$ both sides gain
different names distinguishing $yK,-yK$ in all active
columns of this row, and moving one step to another
row contradicts the off-row test. Thus the opposite
end must bear a surplus.

If that end reads a singleton too, its singleton is
$b$ by $f\ge0$, and $f=1$. Any internal name gained
from $yK$ distinguishes $yK,-yK$. Indeed the only
internal exception to opposite values is the surplus
name, already present at $yK$. The missing $b$ also
distinguishes the two vertices. Thus neither gain
is possible by [the remaining-distance test](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).

The last case has the empty reading with surplus
opposite $a$, giving $f=0$. From $yK$ the same argument
with internal names forces the gain of $b$ in every
active column. Thus $-yK$ cannot gain $b$ in any active
column by off-column disjointness. Neither step can
change $a$ since it distinguishes the starts.
At the initially fixed cell $yT$ therefore contains
both $a,b$ and $-yT$ neither. Yet at $xT,-xT$ each
such name is either present on both sides or present
on one side, with at most one name missing on each
side. Achieving the claimed readings at $yT,-yT$
would require a transfer. This contradicts our choice.

## Without a clean singleton

The states left at $yK,-yK$ are clean $H$, a singleton
with surplus or the empty reading with surplus. For two
marks the names differ, since they lie on the two
different departures. Subtract one per mark from
the reading distance to get $f$. When $f=0$ both
offsets would have to be zero by the steps to $T$.
This excludes two clean readings of $H$, a clean $H$
opposite a marked singleton and two different marked
singletons. Two marks with closer readings give $f<0$.
The only remaining case is clean $H$ opposite the empty
reading with surplus, giving $f=1$. Neither exterior
step can change $a$ or $b$ since they distinguish the
two starts. This again gives both names on one side
and neither on the other, the same transfer contradiction.
