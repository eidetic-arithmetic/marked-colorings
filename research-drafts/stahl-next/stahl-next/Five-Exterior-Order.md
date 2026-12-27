# A gap of two between the sum of the first thresholds and the dimension

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Strict threshold sum](Five-Strict-Sum.md#the-theorem) ·
[Outer comparisons](Five-Crossing-Columns.md#every-opposite-overlap-is-determined) ·
[Ordinary orientation](Singleton-Winding.md#the-orientation-lemma)

## Theorem

In the [actual marked setting](Opposite-Slices.md#two-distances)
take a complementary monotone extension minimizing the sum
of Hamming distances on exchanges. Let $r,q,t$ be the first
distances attaining excess at least three, four, five, and put
$m=n-t$. Then
$$
                              q+r\le n-2 .
$$

More generally, for **any** such extension without minimization,
we have the implication
$$
                         m\le r\quad\Longrightarrow\quad
                              t-q\ge r-1 .                      \tag{1}
$$

For the first assertion use [strictness](Five-Strict-Sum.md#the-theorem)
and suppose $n=q+r+1$. Then $q\ge r+2$ since
[$n\ge 2r+3$](Three-Residual-Colors.md#result). We have
$q<t\le n-2$ by the [first five units](First-Five-Units.md#result),
so $2\le m\le r$. At $m=2$ the [last-distance theorem](Last-Five-Bound.md#theorem)
gives $2q\le n$, impossible. Hence $m\ge3$, giving
$t-q=r+1-m\le r-2$. This contradicts (1).

## Recovering the four clean readings

Suppose $m\le r$ and $t-q\le r-2$. Put $p=r-1$.
Then
$$
                 2\le p<r,\qquad m<2p<t,\qquad
                 2p\ge n-q,\qquad t-p<q .                     \tag{2}
$$
Indeed $r\ge3$, and $t\ge 2r-1$ since two intervals of
length at most $r-1$ can contribute at most four units
of excess. Also $n-q=m+t-q\le2r-2$, and $t-p<q$
by the bound assumed on $t-q$.

Use the notation of the [strict-sum proof](Five-Strict-Sum.md#the-theorem).
Take a shortest five-unit interval $X=IK$, $Y=JK$, with
$X,Y^c$ high after orientation. Write $V=(IJK)^c$.
The [rank test](Five-Row-Range.md#result) gives full common
loss lists. Thus the [common realization](Five-Crossing-Columns.md#common-realization-on-the-outer-ranks)
applies since $m\le r<q$. It supplies the two exact outer ranks
at $p,t-p$, with the reading $RPQ$ on the first and $RQ$
on the second.

For a $t$-set $x$ on $I\cup J$ put $a=|x\cap J|$,
and let $-x$ be its complement within $I\cup J$.
Apply the [two comparisons](Five-Strict-Sum.md#the-two-comparisons)
to $xK$ at each interior rank $p<a<t-p$. The distances to
both ends are below $q$. On comparing to disjoint moves,
the distances are $p+a,p+t-a$, **strictly above** $n-q$
by (2), so again the excesses are nonnegative. Thus both
comparisons and the [four clean readings](Five-Strict-Sum.md#four-clean-readings)
hold on the band $p\le a\le t-p$, using the outer ranks
directly at equality.

All internal point lists are therefore correct, all other
values fixed except for the readings along the path
$$
                        LRQ,\quad RQ,\quad RPQ,\quad PQ .       \tag{3}
$$
Write $H_x$ for the reading at $xK$ and $h_x$ for its
index from left to right. An edge changes $h_x$ by at
most one. The opposite excess
$$
                   g_x=E(xK,(-x)K)=|H_x\triangle H_{-x}|
$$
equals the distance in (3).

On an edge the two sides cannot strictly reverse their
order. Such a reversal would interchange consecutive
readings. It gives a full step and two exterior intervals
of length $m\le r$ and excess two, with all the step
differences preserved on replacing $K$ by $V$. This is
[simultaneous freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction).
If $m<r$, a tie $H_x=H_{-x}$ is impossible too, since
the exterior excess $E(xK,xV)=3-g_x$ would be three.
Thus a path from any choice to its opposite already
gives the contradiction in this case.

For the rest of the proof take $m=r$. We order the two
sides at every tie, including when some lists of its
shortest three-unit interval are short.

## Exterior steps at a tie

For an exterior cell $e=(u,v)\in K\times V$ put
$T_e=K-u+v$ and let $S_x(e)$ denote the changes from
$xK$ to $xT_e$. The same notation applies to $-x$.
Call two cells separate if they differ in both indices.

At a tie all these steps are full, avoid every internal
list, and satisfy
$$
             S_x(e)\cap S_{-x}(e')=\varnothing
                       \qquad(e,e'\text{ separate}).           \tag{4}
$$
These are the [first and last step rules](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
on the shortest three-unit interval $xK,xV$, since $(-x)K$
is the complement of $xV$. Its [common row and column lists](Signed-Intervals.md#an-additive-array-of-exterior-distances)
have size at most $s$. They cannot have a short row and
a short column simultaneously. Indeed at their intersection
the array formula would give excess at least six at distance
$n-r=t$, whereas at that distance excess is at most five
by the one-step bound and minimality of $t$.

For each neighbor of $H_x$ on (3) call the one name changing
towards it a **direction**. The lower-index neighbor gives
the decreasing direction and the higher-index neighbor the
increasing direction, when present. At a low reading these
directions would be gains and at a high reading losses.
Call such a direction frequent at $x$ if it occurs in
$S_x$ on at least $r-1$ columns for gains or $r-1$ rows
for losses. Membership depends only on that index by
fullness.

A frequent direction on one side occurs nowhere on the
other side by (4), since $r-1\ge2$. Nor can both directions
be frequent on the same side. Only the two internal
readings of (3) need consideration.

* At $RQ$ the directions are gains of $L,P$. If both
  are frequent at $x$, some gain column uses both
  because $2(r-1)>r$. That column is short, since its
  $s+1$ gains include two exclusive names. On the
  opposite side all steps must lose $Q$. Indeed the
  excess at $(-x)K$ from $X$ is three. A further full
  exterior step must hit one of those differences,
  since the distance increases by one but remains
  below $q$. Here a tie is strictly inside the band,
  as the two outer readings differ. The differences
  outside the internal lists are $L,P,Q$, and $L,P$
  are unavailable at $-x$. Hence $Q$ is lost in every
  row there. By (4) it is exclusive, so those rows of
  $s$ losses are short. This contradicts the array bound.
* At $RPQ$ the directions are losses of $P,R$. Use
  excess three to $Y$, with non-list differences
  $P,R,W$. Two frequent losses on one side require
  a short row, and force $W$ gained in every column
  on the other, giving short columns.

## Ordering a tie

Give $x$ the larger side at a tie if an increasing direction
is frequent at $x$ or a decreasing one at $-x$. Give it
the smaller side for the reverse conditions. These rules
are consistent by the preceding section. If neither applies,
break the tie by comparing the full arrays $S_x,S_{-x}$
in any fixed total order. They are different since equality
would give a common list of size $s+1$. This assigns opposite
orders at $x,-x$.

For adjacent ties with the same reading the arrays coincide
on each respective side. Indeed the $2s$ changing internal
names persist at a common exterior step. Thus the two
exterior change sets differ on at most one name and have
the same size, proving equality.

Suppose adjacent ties $x,y$ have different readings, with
changing name $b$. On each cell at least one of $S_x,S_y$
contains $b$. Otherwise at the new exterior choice all
$2s+1$ internal step differences would persist, forcing
identical exterior changes. But one side gains $s+1$
names and the other gains only $s$. Likewise for $-x,-y$.

If $b$ occurs anywhere at $-x$, it is absent at $x$ on
all cells separate from that occurrence, hence present
on all those cells at $y$. By (4) this makes it absent
everywhere at $-y$, since one can avoid two given rows
and columns. So it occurs everywhere at $-x$ and $y$
and nowhere at $x$ and $-y$. If initially absent at $-x$
it occurs everywhere at $-y$ and $x$ by the same argument.
In either case the two orders agree, since the direction
on (3) reverses when viewed from its other end.

## A neighbor with unequal readings

We give the remaining compatibility argument, extending
the [ordinary orientation lemma](Singleton-Winding.md#the-orientation-lemma).
Let $x$ be a tie and $y$ a neighbor with $H_y\ne H_{-y}$.
Write $M$ for the names distinguishing $yK,(-y)K$.
This includes all internal names. Put $f=g_y\in\{1,2\}$.

For $F=S_y(e)$ write $d_F$ for the step excess, and use
$G=S_{-y}(e')$ for a separate cell. The
[remaining distance comparisons](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)
apply since the exterior interval of length $r$ has
excess $3-f$. Explicitly,
$$
 \begin{aligned}
         3-f-d_F+2|F\cap M|&\le2,\\
         3-f-d_F-d_G+
            2\bigl(|F\cap G|+|(F\triangle G)\cap M|\bigr)&\le2 .
 \end{aligned}                                                  \tag{5}
$$
The first also holds on the other side.

If $f=1$, only one reading has changed, say at $y$ by
the name $b$. Every exterior step at $y$ avoids $M$
by (5). Thus $S_x(e)$ must include $b$ for every cell.
Otherwise the entire full step from $xK$ to $yK$ persists
at $T_e$, requiring identical exterior changes, impossible
by the two different offset capacities. This gives precisely
the order required by the neighbor.

Suppose $f=2$. Write $b,c$ for the changes in going from
$H_x$ to $H_y,H_{-y}$ respectively. We claim
$$
         b\in S_x(e)\quad\text{or}\quad c\in S_{-x}(e')
                   \qquad(e,e'\text{ separate}).               \tag{6}
$$
It suffices to consider $x$ low and both new readings high.
The other case interchanges gains and losses in the argument.

Suppose both inclusions fail. Then $F$ must touch $M$,
or again the $2s+1$ changes, including $b$, would persist
at $T_e$ and require the $s+1$ exterior gains at offset
one. Likewise $G$ touches $M$. By (5) both exterior steps
are full and meet $M$ in the same single name. That name
cannot be $c$, since $F$ would still miss $b$ and every
internal name, giving exactly the same impossibility.
Similarly $G$ rules out $b$.

Thus the common name is internal. At $xT_e,yT_e$ there
remain at least $2s-1$ internal differences and the difference
$b$. If the common name were gained at $y$, then $F$
could gain only $s-1$ further names. Yet $S_x(e)$ gains
$s+1$ names outside the internal lists and $b$. The
original values agree on all these names. This forces
at least two more differences, impossible. So the common
name is lost at $y$ and, by the other comparison, also
at $-y$. Their initial values on it are opposite, proving
(6).

At a low tie, (6) says that a column missing $b$ at $x$
and one missing $c$ at $-x$ cannot be distinct. Thus one
of the two directions is frequent on its indicated side.
Use rows at a high tie. This proves agreement of the order
with every unequal neighbor, including $f=2$.

## Conclusion

We have a strict order at every position, reversing under
opposition and unchanged across any edge. Yet the band is
connected. Exchange within each pool to arrange inclusion
of the departure and arrival sets, then change the rank
monotonically. This contradiction proves (1) and hence
the theorem.
