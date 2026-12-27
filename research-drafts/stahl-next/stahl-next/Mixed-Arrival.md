# A restoration on a short exterior column

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Pair matches](Pair-Mates.md) · [Exterior lists](Matched-Exterior.md)

## Result

Take the [central band and full shortest four-unit interval](Matched-Exterior.md#result)
when $q+r=n$. Suppose $xK,-xK$ both read clean $LR$.
All exterior rows are full and there is a short column
by [the row theorem](Pair-Row-Shortages.md#result).
Write $U$ for all the internal lists. For an exterior
first step $T=K-u+v$ in a short column the two change
sets are
$$
          D_u\sqcup B_v+\alpha+\xi,\qquad
          D_u\sqcup B_v+\beta+\eta,
$$
where $D_u$ are the common losses of size $s$, $B_v$
the common gains of size $s-1$, $\alpha,\beta$ the
two distinct repeated losses and $\xi,\eta$ the two
exclusive gains of the column.

Choose any $u$ with $D_u$ avoiding $L,R$. Such a
choice exists since $r\ge3$. The interval $xT,-xT$
is a shortest four-unit interval with full common
lists by [alternating shortages](Alternating-Shortages.md#result).
Its starting offsets are zero. Write $\lambda,\mu$
for the two distinct gain extras on its internal
first steps from $xT,-xT$. Then **at least one of**
$$
                         \lambda=\alpha,\qquad \mu=\beta
$$
holds. In the case $\lambda\ne\alpha$, one has
$\alpha\in\{L,R\}$ and, for all but at most two
departures $i$ from $x$, the mixed step
$xK\to(x-i)(K+v)$ is full with losses $N_i+\alpha$
and gains $B_v+\xi$. Here $N_i$ is the original natural
list of $i$. The opposite case has the reversed statement.
If both equalities hold, then on every same-pool
internal step avoiding the four names as below,
$yK,-yK$ read different clean singletons.

## An internal step avoiding the four names

The distinguishing set of the new interval is
$U\sqcup\{\alpha,\beta,\xi,\eta\}$. Take an internal
step $y=x-i+j$ with $i,j$ in the same pool, choosing
the indices so the new common lists of the cell
avoid the four displayed names. On each side of the
new interval just two of these names are present, so
at most two departures and at most two arrivals are
excluded. Each pool has at least three of each.
The changes from $xT$ to $yT$ and from $-xT$ to $-yT$
use the same $2s$ names in $U$ and the respective
extras $\lambda,\mu$. In particular $yT,-yT$ have
offset one.

If $\lambda\ne\alpha$ the changes along
$xK,xT,yT$ are disjoint. Indeed among the exterior
changes the only possible gain at $xT$ outside $U$
and distinguishing the new endpoints is $\alpha$.
Thus the two-step interval has excess two, and every
middle vertex gives two full steps using only these
changes. In particular $xK\to yK$ is full. From a clean
$LR$ a full step within the band can only give a clean
singleton, or the empty reading with surplus on the
departure by the [one-error rule](Static-Exterior.md#result).
An error requires changing the reading since $LR$
cannot carry an error. An erroneous singleton would
give a short step, and the remaining error readings
differ by at least three bits. But among $L,R$ only
$\alpha$ could have changed along the two-step interval.
So $\alpha$ is one of them, $yK$ reads the other
cleanly, and the losses are $N_i+\alpha$.

The path through $(x-i)(K+v)$ gives the claimed full
mixed step. It has the same losses and uses the gains
of $xK\to xT$, since [full steps](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
have their losses and gains determined by departure
and arrival respectively. This works for every $i$
not excluded above by taking an appropriate $j$.

If also $\mu\ne\beta$, the opposite mixed step
$-xK\to(-x-j)(K+v)$ would likewise be full with
losses $N_j+\beta$ and gains $B_v+\eta$. The two
mixed targets are at distance $q-1$. They differ on
the internal lists except those of $i,j$, and on
$\alpha,\beta,\xi,\eta$. Their excess is four,
contradicting minimality of $q$.

## Two restorations require different singletons

Suppose $\lambda=\alpha,\mu=\beta$. The choices
$yT,-yT$ then both contain $LR$, and respectively
also $\xi,\eta$, which are absent at $xK,-xK$.
At $yK,-yK$ the possibilities are the clean pair,
a clean singleton in the pair, or an empty reading
or singleton with surplus on the departure.

Both steps from $yK,-yK$ to $yT,-yT$ lose the $s$
names of $D_u$ and gain $B_v$ and their respective
$\xi,\eta$. Thus a singleton at offset one or an
empty reading at offset zero cannot gain the further
missing members of $LR$, by capacity. Both sides
are clean. They cannot both retain $LR$ at $K$ by
[isolation](Matched-Exterior.md#propagation).

If the two readings at $K$ differ by one then that
difference cannot disappear at $T$, by the
[remaining-distance test](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
Suppose both read the same singleton, say $L$.
The exterior interval at $y$ is shortest with excess
three. Its row lists are all full since on every row
of the chosen column the new excess between $yT,-yT$
is two, by the [two-block equations](Alternating-Shortages.md#two-blocks).
In particular the two exterior changes in our chosen
cell have the same losses $D_u$. Both sides gain $R$
in this column. In each of the remaining columns,
neither can gain $R$ by off-column disjointness.
Thus both must gain $Q$ in every remaining column,
by using the chosen row avoiding $L$ and the
[three-set test](Matched-Exterior.md#the-state-and-its-exterior-changes).
There are at least two such columns, again impossible
by off-column disjointness. The case of singleton
$R$ is symmetric.

## In particular two restorations require a unique short column

For any active column in the same row $u$, at least one
member of $LR$ belongs to **both** $yT,-yT$ for every
neighbor $y$. Indeed unless $\{\alpha,\beta\}=\{L,R\}$
one member was present at both $xT,-xT$ and persists.
Otherwise the restored name is a gain extra, so it
is not on a common list and the opposite step cannot
lose it.

Suppose both restorations occur and fix $y$ as above,
reading different singletons on its two sides. The
two exterior steps in this column gain the respective
missing members. In any further active column in this
row at least one side gains its missing member as well.
Compare with the opposite gain in the original column.
Move the latter to a different row. It remains full,
since otherwise its excess is at most $-1$ by the
offset change and the [off-row comparison](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)
gives at least $3-2-1+1+2=3$ at distance $r-2$,
using the first gain. Thus it keeps all its gains.
The two distinct gains of names differing at $yK,-yK$
now give excess at least $3-2-1-1+4=3$, again
impossible.
