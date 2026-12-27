# No static exact match in the central band

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Exact matches](Matched-Exterior.md) ·
[Alternating shortages](Alternating-Shortages.md)

## Result

In the setting of [matched exteriors](Matched-Exterior.md#result),
suppose
$$
                      r\le |x\cap J|\le q-r .
$$
Then **every exact match at $x$ is clean and ordinary**.
In particular, no error on a name outside the internal
lists can persist on both sides.

Suppose instead that the match has a static error on
$c$. Write $N_i$ for the internal lists and $U$ for
their union. We use
$$
                    f(y,T)=E(yT,-yT)=3-E(yT,y\bar T).
$$
The two possible states at $xK,-xK$ are an empty reading
with static surplus or $PQ$ with static omission. Both
have offset zero. At least one direction of the exterior
arrays has **every** common list short, so
$$
                  f(x,T)=4\qquad (T=K-a+b,\ a\in K,\ b\in V).
$$
Every one of these four-unit intervals has full lists
by [alternating shortages](Alternating-Shortages.md#result),
and both endpoints have offset one.

Fix an internal neighbor $y=x-i+j$ with $i,j$ in
one pool, either $I$ or $J$. In particular
$-y=-x-j+i$. At every $T$ as above both steps from
$xT,-xT$ to $yT,-yT$ are full, their changes are among
the names distinguishing $xT,-xT$, and
$$
                   f(y,T)=2,\qquad z(yT)=z(-yT)=0.           \tag{1}
$$
Consequently if $f(y,K)=0$, its exterior arrays have
all common lists full by the [two-block equations](Alternating-Shortages.md#two-blocks),
and $yK,-yK$ have offset one by their steps to $yT,-yT$.

All the neighbors in use at exterior $K$ lie in the
original band. The [one-error argument](Error-Selectors.md#two-errors-are-impossible)
applies there. For its unmarked step one may exchange
within a point pool, avoiding both marks since both
parts in each pool have size at least $r\ge3$. We
also use the [leaf orientation](Ten-Coordinates.md#which-errors-can-occur-at-a-leaf).
At each of $yK,-yK$ call the step a correction if
$c$ has changed. Without correction, the sole error
is still $c$ and the reading must be unchanged, since
the two possible static readings differ by two bits.
The steps cannot both have no correction, since then
$f(y,K)=0$ at offset zero.

## The empty reading

Here correction loses $c$. By the loss capacity $s$
it forces a surplus on the departing list. Its reading
is empty or a singleton $L,R$ by the step bound.
Both sides cannot correct. The two surpluses on the
different departing points would each subtract one from
$f(y,K)$, which must be nonnegative. So their readings
would have to be different singletons, impossible since
$i,j$ lie in the same pool.

With just one correction, $f(y,K)\le1$ since the
surplus and $c$ contribute opposite units. Hence
$E(yK,yV)\ge2$. The first exterior changes at $yK$
are confined to the distinguishing names of this
interval by the bound two on the remaining distance.
The same applies from $-yK$. Thus the difference on
$c$ persists at $yT,-yT$ for every exterior cell.
This requires $xT,-xT$ to differ on $c$ as well.

But the loss lists at $xK,-xK$ must agree. Indeed,
if a row is short all columns are full, so the gain
lists on each side are disjoint common lists plus
one repeated extra, as in the [array calculation](Signed-Intervals.md#rigidity-on-all-proper-intermediates).
Here the one repeated extra on each side follows
already by comparing two columns at fixed row.
Some row on one side avoids $c$ by off-row disjointness
against the other side. In that row every gain list
has to hit both $LP$ and $RQ$ by the three-set test
in [matched exteriors](Matched-Exterior.md#the-state-and-its-exterior-changes).
Choose the pair not containing the extra and avoid
its at most two columns. This contradiction proves
that all rows are full. Since $c$ was present on
both sides, equal losses preclude the required
difference.

## The center $PQ$

Here $c$ is initially absent. On correction it is gained.
The possible targets are

* clean $PQ$,
* $PQ$ with a point error on one of the moving lists,
* $LPQ$ or $RPQ$ with an omission on the arrival.

Indeed a clean correction spends the only extra change.
An additional error must mark a moving point and permits
at most one reading change. This gives the list by
[the error table](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces).
All claims apply on each side with its own departure
and arrival.

### The configurations at a neighbor

With one correction only, the targets must be clean $PQ$
or an omitted triple on the correcting side, and
unchanged on the other. Indeed an erroneous $PQ$ would
give $f(y,K)=0$ and the unchanged side has offset zero.
Thus $f(y,K)=1$ with offsets one and zero.

With two corrections, two clean $PQ$ would give an
exact match of that pair with full exterior arrays,
[already excluded](Matched-Exterior.md#full-exterior-lists).
A single point error subtracts one from $f$ relative
to the reading distance, so must be at a triple.
With two different erroneous names, both subtract one,
so the readings have to be two different triples.
With a common erroneous name one side has a surplus,
the other an omission. The surplus is at $PQ$ with
offset two. The other reading cannot also be $PQ$ since
that would give $f(y,K)=0$ at a wrong offset. Thus
the possibilities with two corrections are

* $f(y,K)=0$ with offsets one and one,
* $f(y,K)=1$ with offsets two and one in some order,
  and a common erroneous name.

In particular when $i,j$ lie in the same point pool,
two corrections require a triple on one side and
$PQ$ on the other. Two triples would have the same
leaf name by orientation. The only point error possible
at the $PQ$ in this case is a surplus on the very
name omitted at the triple.

### Exterior changes at the neighbor

For either step from $yK,-yK$ replacing $K$ by $T$
the excess is zero or one. Indeed the full exterior
distance $r$ has excess $3-f(y,K)\ge2$, and the
remaining distance has excess at most two. The first
changes are confined to names **agreeing** at $yK,-yK$,
since a change outside the differences of the full
exterior interval would cost two on concatenation.
By (1) the first step is full at offset one and has
excess zero at offsets zero and two. Thus when $f(y,K)=0$
both steps are full, and when $f(y,K)=1$ exactly one is.

Moreover changes from $yK$ in one exterior cell and
from $-yK$ in a cell in a different row and column are
disjoint. To see this, complement the latter step
to make a reverse step at $yV$. Call the two change
sets $A,B$ and their excesses $e_A,e_B$. At distance
$r-2$ we obtain
$$
                  3-f(y,K)-e_A-e_B+2|A\cap B|\le2 .
$$
The first three terms give one in each case. Finally,
at least one of $yK,-yK$ has full steps throughout,
so on that side the losses depend only on the row.

### The side carrying the corrected name

The exterior first steps from $xK,-xK$ gain $c$ on
exactly one side in every column. Indeed for a given
column their gain lists are independent of the row.
If neither gained $c$, then both $xT,-xT$ would omit
it throughout that column, and so would $yT,-yT$ by
confinement on the four-unit interval. A single
correction at $K$ is impossible since its $c$ difference
persists at $T$. With two corrections both exterior
steps at the neighbor would lose $c$ in every row of
this column. On at least one side those losses are
independent of column, contradicting disjointness
off the row and column. Nor can both sides gain $c$
in a column, by off-column disjointness in the exterior
arrays at $x$ and the existence of another column.
The side gaining $c$ is therefore the same throughout,
say $x$.

For each $T$, on the four-unit interval starting at
$xT,-xT$, a name present only at $xT$ cannot become
present at both $yT,-yT$. Indeed either it is on a
common list so the steps agree on changing it, or
it is outside the common lists and cannot be gained
on the second step. Thus $c$ is present at most once.
It is also present at least once. For one correction
at $K$ this follows by persistence, and for two it
follows by disjointness. If both exterior steps at
the neighbor lost $c$, both would retain it at a
cell off that row and column.

Consequently $c$ transfers sides from $xT,-xT$ to
$yT,-yT$ only on at most one internal row $i$ at
fixed $T$, since transfer requires it to be on a
common list of the new four-unit interval. In all
other rows it stays present on the first side only.

## When all exterior columns at the match are short

At the match all exterior rows are now full, so the
two first steps have identical loss sets $D_a$ of
size $s$. The [static calculation](Matched-Exterior.md#a-static-match)
gives the two gain sets
$$
                    B_b+c+\gamma_b,\qquad B_b+L+R
$$
where $B_b$ is common of size $s-1$. In particular
$\gamma_b$ is initially absent. Fix one $T$.
The names distinguishing $xT,-xT$ are exactly
$$
                       U\ \sqcup\ \{c,\gamma_b,L,R\}.
$$
Take $i,j$ in the same pool. Choose $i$ avoiding the
possible row transferring $c$, and $j$ avoiding the at
most two columns transferring $L,R$ from the second
side to the first. This is possible since the two
parts of the pool each have size at least three.

At $yK$ there is a correction since $c$ is present
at $yT$ alone. There cannot be a triple at $yK$.
Its added leaf name would differ from the opposite
reading by the same-pool choice. It would thus persist
at $yT$ and require the avoided transfer. Hence $yK$
reads $PQ$ cleanly or with a surplus on the name
omitted at $-yK$. In either case **every** internal
list name present at $yK$ differs at $-yK$. Thus
none can be lost at $yT$. The surplus case uses
that the name present by surplus is absent on the
other side by omission.

The number of losses on $yK\to yT$ is $s+1$ in both
cases, from offsets one or two to zero with excess
one or zero respectively. Outside $U$ the only
possible losses are in $D_a$. Indeed $c$ stays present
and $\gamma_b,L,R$ were absent. All names outside the
displayed distinguishing set retain their values
from $xT$ to $yT$, and $yK$ agrees with $xK$ outside
$U$ except at $c$. This contradicts $|D_a|=s$.

## When all exterior rows at the match are short

The columns are full, so the gains are $B_b+c$ and
$B_b+\lambda$ with common lists of size $s$. The
losses are $D_a+\alpha_a,D_a+\beta_a$ with $D_a$
common of size $s-1$.

Here $\lambda$ is $L$ or $R$. Otherwise choose a
column avoiding $L,R$ in $B_b$, possible since $r\ge3$.
In every row the second array would then have to
lose both $P,Q$ by the three-set test (1) of
[matched exteriors](Matched-Exterior.md#the-state-and-its-exterior-changes).
This is impossible since the common row lists are
disjoint and only one extra loss is available in
each row. Say $\lambda=L$. At a column avoiding $R$
each second step must lose $P$. Hence $\beta_a=P$
in every row by off-row disjointness.

Fix a column avoiding $R$, and take $i,j$ in the
same pool requiring $RPQ$ for a triple with omission
on that arrival. In every exterior row, $R$ is absent
at both $xT,-xT$ and consequently at $yT,-yT$.
Thus no correction can give a triple, since that
reading difference would persist. There must be a
single clean correction. For the fixed column choose
a row $a$ first and avoid the possible internal row
transferring $c$ when choosing $i$. Thus the clean
correction occurs on the first side, and $c$ stays
present at $yT$ in **every** exterior cell by persistence.

For any exterior step, the changes at $-yK$ have
excess zero and avoid $U$ and $c$. The step $-xT\to-yT$
already spends $2s$ changes on $U$. Hence the exterior
changes at $-yK$ differ in just one name from those
at $-xK$. Their sizes are $2s$ and $2s+1$ respectively,
and the smaller has $s$ losses and $s$ gains. Thus it
uses all the losses $D_a+P$ from $-xK$. In particular
every exterior step at $yK$ avoids $P$ by disjointness
off the row and column.

But at $yK$ the exterior step needs $s+1$ losses.
For the chosen column the distinguishing names at
$xT,-xT$ are $U$ and $c,L,\alpha_a,P$. Outside these
the only possible losses are the $s-1$ names of $D_a$,
as in the preceding case. The step avoids $U,c,P$,
and $L$ is absent. Even including $\alpha_a$ leaves
at most $s$ possible losses. This last contradiction
proves the result.
