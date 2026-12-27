# No surplus on the next two middle ranks

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The even rank](Even-Central-Rank.md) ·
[The first two thresholds](Opposite-Slices.md#two-distances)

## Result

Take a minimizing extension in the actual marked
setting with $q+r=n$ and $q=2r+1$. Thus $r\ge5$
by the [price through fourteen](Fourteen-Signs.md#the-theorem)
and earlier prices. Fix a
[full four-unit interval](Full-Four-Interval.md#result)
$X=IK,Y=JK$ oriented with offsets one. Write
$L,P,R,Q$ for the residual names, $N_i$ for the
natural lists, $U$ for their union, $V$ for the
unused exterior, and $-x$ for the complement
of $x$ in $I\cup J$.

Our graph consists of internal choices $x$ with
$p=|x\cap J|$ equal to $r$ or $r+1$, adjacent by
any one exchange staying in the two ranks. Read
$x$ at exterior choice $K$. Then **only the following
states occur**.

* The clean pairs $PQ$, also $PR$ in the lower rank
  or $LQ$ in the upper.
* The clean singletons $P,Q$.
* The pair $PQ$ with a single omission, on a present
  point list or a static name.

The pairs in the first item are high, at offset one.
The other states are low, at offset zero.

## Preliminary list

Write $e=E(X,xK)$ and $f=E(Y,xK)$. Both are at
most three and their sum is four plus twice the
number of static errors. We use the
[one-error and leaf rules](Static-Exterior.md#result)
on this band. First take $p=r$.

If $e=2$ or $3$, every first step from $X$ toward
$xK$ uses only distinguishing names, since the
remaining distance $r-1$ allows excess at most
two. Thus $L$ has gone and all selected lists
(on $I\setminus x$ and $J\cap x$) are correct.

* At $e=2$ the only possibilities are clean $PQ,PR$
  and clean empty. Indeed an unselected error would
  require a reading at distance one from $LP$ with
  $L$ absent, hence $P$ with an error, impossible.
* At $e=3$ the interval from $X$ is shortest with
  [full lists](No-Short-Columns.md#result), hence $x$
  is low. The possibilities are clean $R,Q$, the
  empty reading with a surplus, or $PQ$ with an
  omission. A static surplus is impossible. Every
  step back towards $X$ has the original natural
  lists and gains an extra different from $L$, as
  in [the even calculation](Central-Deletions.md#preliminary-alternatives).
  This extra must be $P$. The new state would have
  a static error at distance $r-1$ from $X$,
  impossible by the sum of the two excesses.

At $e=1$ the reverse comparison at $Y$ makes all
unselected lists correct and $R$ absent. If $L$
stays all lists are correct, since a selected
error together with $L$ would miss two names
of a common first step at $X$ and leave excess
at least four. Otherwise the distance of the
reading from $LP$ is one plus the number of
selected errors. This gives clean $L,P,LPQ$ or
one error at the empty reading or $PQ$. An
omission at the empty reading would have offset
$-2$, impossible on a same-rank exchange avoiding
the mark by the loss bound.

We rule out offset two here, namely clean $LPQ$
or $PQ$ with a surplus. Exchange towards $X$,
avoiding the possible mark. The gain capacity
$s-1$ requires an omission on the arriving $I$
list at the new choice $w$, which is unselected
there. In fact **no such omission is possible at
rank $r-1$**. Indeed at that rank the excess from
$X$ is one or two, with no static error. If one,
the reverse comparison at $Y$ gives all unselected
lists correct. If two, the selected lists are
correct and $L$ lost as above. An unselected
error forces the reading $P$ with that sole error.
Compare with $X-i+j$ at distance $r$, using the
unselected erroneous point $i$ and any unselected
$j\in J$. The excess is $2+1-4=-1$, since $L$
and the erroneous name both changed from $X$.
After complementing $X-i+j$ we have a shortest
four-unit interval, whose offsets must belong
to $\{0,1\}$ by the
[endpoint calculation](Opposite-Slices.md#endpoint-lists-at-four-units).
An omission at $P$ would give offset minus one,
impossible.

For $p=r+1$ reverse the pools and endpoints.
Consequently in addition to the asserted list
we need only consider clean $L,R$, clean empty,
and the empty reading with a surplus on a missing
point list.

## A propagation test for marked choices

On the two ranks let $A$ contain no opposite pair
and suppose each $x\in A$ marks one missing point.
Assume every exchange leaving $A$ inserts the mark.
Then **every** exchange inserting the mark leaves
$A$. Indeed put the exchange on an antipodal cube
obtained by pairing within each pool with a single
mixed pair. This is always possible. For an exchange
within one pool, choose the mixed pair among the
remaining points so as to balance the pools, then
match the remaining chosen and unchosen points
within each. For a cross-rank exchange make it the
mixed pair.

On that cube each vertex in $A$ has at most one
exit. A shortest path to the antipode from a uniform
corner, exchanging the pairs in random order, has
expected exits at most the density of $A$ on the
cube. Every path starting in $A$ exits, giving
equality and proving the assertion. The same holds
for marks on present points and departures.

Suppose further that on an edge inside $A$ a
change of mark requires that the new mark be
the just departed point. This would give an
exit on the reverse step, so the mark stays
fixed. If $A$ is nonempty it is now exactly
the half of the graph missing one point $h$.
Indeed this half is connected, as is the half
containing $h$, by connectivity within ranks
and the availability of a cross-rank step.
Opposition excludes all remaining positions.

Apply the test to empty readings with a surplus.
They cannot be opposite each other by negative
excess. Mark the missing point bearing the
surplus. If this point remains missing, a changed
surplus must be on the departure by the step
bound. The target cannot read clean empty since
the reverse step would lose a whole natural list
at offset minus one. Any other reading would
require correcting the old surplus and changing
a reading bit, in excess of the step bound even
allowing a new error on a moving list if the
reading is $PQ$. Thus the test applies.

If any such reading exists we therefore have
a fixed surplus $\eta\in N_h$ throughout the
half missing $h$, since the name also cannot
change with the same mark. Say $h\in I$ by
symmetry. Write $C$ for the half containing
$h$. Every $x\in C$ is opposite the surplus,
so it cannot read clean empty. Moreover on
an exchange removing $h$ within the same
pool, a $PQ$ reading with an omission at
$x$ must omit a name $\zeta\in N_h-\eta$.
Indeed changing both reading bits requires
both errors to save a natural change, or
the step bound fails. Equal errors save
nothing. Thus on $C$ the possibilities are
clean singletons, clean pairs, and these
omitted pairs.

## One absent gain throughout the half

Let $g(x)=E(xK,-xK)$. On $C$ this is one at
clean pairs and zero otherwise. At either
value every exterior step $K\to T=K-u+v$
on either side avoids the names distinguishing
$xK,-xK$, by the
[remaining-distance test](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
Call these names protected. They include every
internal list except possibly $N_h$. At zero
the steps are full, with common disjoint losses
$D_u$, common disjoint gains $G_v$, and a
different repeated gain extra on each side by
[full lists](No-Short-Columns.md#result) and
[rigidity](Signed-Intervals.md#rigidity-on-all-proper-intermediates).

Assign to $x\in C$ one name $b(x)\in RQ$.

* At $g(x)=1$ use the member of $RQ$ missing
  from the pair.
* At $g(x)=0$ use the repeated gain at **the
  opposite choice $-x$**. Indeed that choice,
  missing $h\in I$, has the empty reading with
  surplus $\eta$, so has excess three from $Y$.
  Every exterior step must hit $R,Q$ or $\eta$
  since the new distance to $Y$ is below $q$
  and all $J$ lists are protected. Avoid the
  row of $\eta$ if any and the possible common
  columns of $R,Q$ to see that the extra belongs
  to $RQ$.

In both cases $b(x)$ is absent at $xK$ and
is never gained there on an exterior first
step. For the second case this uses protection
if the name is present at $xK$, which would
forbid gaining it at $-xK$, and disjointness
of the extras from each other and the common
lists.

The assignment is constant on $C$. At adjacent
clean pairs the readings agree. At adjacent low
choices in $C$ compare instead the two opposite
choices. Their differences are exactly the two
moving lists, all protected. The full exterior
changes must therefore agree in each cell by
the step bound and parity. Thus their repeated
extras agree.

Let $x$ be high and $y$ low, adjacent in $C$.
Then their palettes differ on the moving lists
and one name $a$ present only at $xK$, since
their errors if any are off the move. The whole
difference is protected on the high side, since
$a$ is a residual name or $\zeta\in N_h-\eta$.
At $yK$ the moving lists are protected. Thus
every exterior step at $yK$ must gain $a$.
Otherwise the full difference persists at
$xT,yT$, requiring identical changes, impossible
since $yK$ gains $s+1$ and $xK$ at most $s$.
Hence $b(y)$ is missing from $xK$ as well,
proving constancy.

## The exchange across halves

If all choices in $C$ are high, they read the
same pair by connectedness. On exchanging $h$
for another point in $I$ the two states would
reverse on opposite sides of the edge. Their
excess on this step is one, contradicting the
[exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension).

So take $x\in C$ low, and let $y=-x-i+h$ in $C$
with $i\in I$. The step $-xK\to yK$ inserts $h$.
On the moving lists the differences consist of
$N_i,N_h-\eta$, also excluding $\zeta$ if $y$
has that omission. The further differences are
the residual names at $y$. Altogether these
give $2s+1$ differences for $y$ high or $2s$
for $y$ low.

All these differences persist on **some**
exterior step to $-xT,yT$. Indeed they are
protected at $yK$. At $-xK$ all $N_i$ are
protected, and the repeated gain is the constant
$b(x)=b(y)$ outside the differences. Avoid
the possible common gain columns of $N_h$
names unprotected at $-xK$ and of the residual
names at $y$. Besides $\eta$, absent from the
difference, at most one $N_h$ name is unprotected,
and $r\ge5$ suffices.

For $y$ high, the full difference would require
identical exterior changes, impossible by gain
capacity. For $y$ low, the difference grows by
at least one on $b(x)$ and stays even by the
two full exterior steps, again impossible.
This excludes the surplus half.

## The isolated singletons

A clean empty reading would need a surplus at
a same-rank neighbor by the loss bound, so it
too has disappeared. On the lower rank a clean
$L$ can now neighbor only a clean $L$ within the
rank. Indeed no available pair contains $L$
and even allowing an omission at $PQ$ cannot
save enough. Thus if it occurs the lower rank
is constant $L$. Then every upper choice reads
$L$ or $LQ$ by adjacency across ranks.

This is impossible by the [ordinary winding
map](Singleton-Winding.md#result), using any
of the antipodal cubes above. So there is no
lower $L$, nor by reversal any upper $R$.
An upper $L$ would require a lower $L$ neighbor
and likewise a lower $R$ requires an upper $R$.
This leaves exactly the alternatives in the result.
