# A short column forces both internal arrays

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[One short column](One-Short-Column.md) ·
[The two comparisons](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)

## Result

Take the [minimizing extension and shortest three-unit
interval](One-Short-Column.md#result) with $q+r=n$.
Suppose there is a short exterior column $v$.
Use the notation of that proof. The exterior steps
from $xK,-xK$ have losses $D_u+\alpha,D_u+\beta$
and gains $B_v+\xi,B_v+\eta$ at this column.
At other columns $w$, both gain $B_w$ of size $s$.
Write $C$ for the $sr+2$ names common to $xK,-xK$
and $U$ for their $2sq$ distinguishing names.

At $T=K-u+v$ use the common lists $W_i,W_j$ of
the new shortest four-unit interval $xT,-xT$,
with internal departure $i\in x$ and arrival
$j\in -x$. They are independent of $u$. Call
$i$ ordinary if $\xi\notin W_i$ and $j$ ordinary
if $\eta\notin W_j$. At most one index on either
side is exceptional. On every ordinary cell the
lists are contained in $U$, since $\alpha,\beta$
are the new gain extras.

**For every ordinary $i,j$ both steps**
$$
                  xK\to yK,\qquad -xK\to -yK,
                  \qquad y=x-i+j ,
$$
**are full**. The first loses $W_i+\alpha$ and gains
either $W_j$ or $W_j$ with one name replaced by $\xi$.
The second loses $W_j+\beta$ and gains either $W_i$
or $W_i$ with one name replaced by $\eta$.

Moreover if $n\ge15$, **there must be an exceptional
index on each side**.

## A comparison with an inactive column

For an ordinary cell define $Y$ by changing precisely
$W_i,W_j$ at $xK$, and $Y'$ analogously from $-xK$.
These are reference palettes. They have common
part $C$ and opposite values on $U$. By restoration
in [one short column](One-Short-Column.md#counting-common-presences)
we have
$$
             P(yT)=Y-D_u+B_v+\xi,\qquad
             P(-yT)=Y'-D_u+B_v+\eta .
$$
In particular $E(xK,yT)=0$ at distance two.
The endpoint offsets are both one, so $z(yK)\le1$.
Indeed the $2s$ gains between the endpoints have
to fit in capacities $s$ and $s+1-z(yK)$. Likewise
$z(-yK)\le1$.

Take $w\ne v$ and put $T'=K-u+w$.
The distance-two interval $xT',yT$ has excess one,
since its changes are the disjoint sets
$$
                 W_i,\ W_j,\ \{\alpha\},\ B_w,
                         \ B_v+\xi .
$$
Consequently each intermediate uses only these
changes, with one step full and the other of excess
zero. Thus $yT'$ has offset zero or one, by the
full step to an endpoint of offset zero or one.

Take another row $h\ne u$ and put $T_h=K-h+v$.
The vertices $yT',-yT_h$ at distance $q+2$ have
excess at least one by complementing and using
$r-2<r$. Since their offsets are at most one,
their intersection has size at most $s(r-2)+1$.
But both contain
$$
                       C\setminus(D_u\cup D_h\cup\{\alpha\})
$$
by confinement on the distance-two interval
and the formula for $-yT_h$. This accounts for
the whole intersection. Hence at $yT'$,

* $\alpha$ is absent and $D_u$ is absent,
* no name in $W_i$ is present.

The second assertion uses that $W_i$ is contained
in $Y'$ and in the palette of $-yT_h$.

## Both extras must be dropped

Write $P$ for the changes from $xK$ to $yK$
and $e$ for their excess. Since
$$
            E(yK,-xK)=2|P\setminus U|-e\le3
$$
at distance $q-1$, at most two changes are
outside $U$. Choose a row $u$ with $P$ avoiding
$D_u$. If $yK$ keeps $\alpha$, the step to $yT'$
must lose all $s+1$ names of $D_u+\alpha$.
This forces $z(yK)=1$ and leaves no other losses.
Thus already $yK$ lacks $W_i$. It lost exactly
these $s$ names from $xK$, since the two offsets
are one. In particular it contains all of $C$.

Let $z=z(-yK)\le1$, $f=E(yK,-yK)\ge0$. If
$-yK$ misses $b$ names of $C$, intersection
with $yK$ gives
$$
                     f\le z-1+2b .
$$
The case $b=0$ requires $f=0$, impossible since
the first step at $yK$ on the resulting shortest
three-unit interval to $yV$ would have to be full
and yet $yT$ also has offset one.

For $b>0$, take a row avoiding all $b$ names
in its $D$-list. This is possible since the
same $q-1$ comparison gives $b\le2$. The step
from $-yK$ to $-yT$ restores all these $b$ names,
each distinguishing $yK,-yK$. If its excess is
$e'$, the [first remaining-distance comparison](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)
requires
$$
                    3-f-e'+2b\le2 .
$$
But $3-f-e'+2b\ge4-z-e'\ge3$, since $z\le1$,
$e'\le1$ and $z=e'=1$ is impossible at final
offset one. This proves that $yK$ drops $\alpha$
and by symmetry $-yK$ drops $\beta$.

## Identifying the lists

On $xK,yT$ the paths through $yK$ have at most
one repeated change, and $\alpha$ is already such
a change. Thus both steps are full. The losses on
the first step are $W_i+\alpha$, since they lie
in $W_i\sqcup D_u+\alpha$ for every row $u$.
Its gains are in $W_j\sqcup B_v+\xi$, since no
second repeated change is possible. At most one
of its gains lies outside $U$, by the $q-1$
comparison with one loss already outside $U$.

To exclude gains in $B_v$, note first that each
side has a single deletion from $C$ and the two
deletions are different. Hence the common part
of $yK,-yK$ has at least $sr$ names. Their
offsets are zero, so $f\le2$. The gains of
$\alpha,\beta$ on going to $T$ touch distinguishing
names. Thus $f=2$, the two gains outside $U$ on
the initial internal steps, if both present,
are different, and $yK,-yK$ have no further
common name. A gain in $B_v$ on the first
internal step would therefore distinguish
$yK,-yK$. It is restored to agreement on going
to $T$, since $B_v$ appears on both sides there.
On the second side this change together with
the restoration of $\beta$ violates the first
remaining-distance bound at $f=2$. This proves
the assertion on the gains, in both orders.

## A transfer in both directions

Suppose first neither index is exceptional. The
two extras are optional, since every departure
loses its respective extra on a full step.
On each side at least $q^2+r^2$ steps lose the
extra, more than half. This contradicts minimality.

If just one side has an exceptional index, use
the other side. On that side every departure
has an ordinary step or is exterior. So the
extra is optional and lost on at least
$$
                       q(q-1)+r^2
$$
steps. This is more than half whenever
$(q-r)^2>2q$, which holds for $n\ge15$ and
$q\ge2r-1$. Indeed for $r\ge6$ use
$(r-1)^2>4r-2$, and for $r\le5$ use $q\ge10$.
The [complementary modification](Single-Restoration.md#minimizing-the-sum-of-distances)
gives the contradiction.
