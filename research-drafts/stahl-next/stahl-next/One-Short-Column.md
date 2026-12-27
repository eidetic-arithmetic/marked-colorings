# At most one shortage on any shortest three-unit interval

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Missing two rows](Missing-Two-Rows.md) ·
[Alternating shortages](Alternating-Shortages.md)

## Result

Take any complementary monotone extension minimizing
the sum of Hamming distances over exchanges in the
[actual marked setting](Opposite-Slices.md#two-distances),
and suppose $q+r=n$. Write a shortest three-unit
interval as $xK,xV$ with $xK,-xK$ at offset one,
interchanging $K,V$ if necessary. Here $-x$ denotes
the rest of the ground set outside $x,K,V$.
Then **all common lists are full except possibly
one column**.

In a short column, the two repeated loss extras of
the original interval are precisely the two gain
extras at the new shortest four-unit intervals
produced by this column, on the respective sides.
This result uses no original internal lists and
no matched-state assumption.

## A mixed step at an excluded index

Write $U$ for the $2sq$ names distinguishing $xK,-xK$.
The remaining names consist of $sr+2$ present at
both and $sr+1$ absent at both. All common row
lists $D_u$ are full by [the absent-name count](Missing-Two-Rows.md#result).
Thus the losses at the two starts are $D_u+\alpha$
and $D_u+\beta$, with $\alpha,\beta$ the remaining
two names present at both. Indeed off-row
disjointness against the other side keeps the
extra losses outside all common lists, so these
two names are forced in fixed order.

Suppose $v$ is a short column, giving gains
$B_v+\xi$ and $B_v+\eta$, with $|B_v|=s-1$.
For $T=K-u+v$ the new shortest four-unit interval
$xT,-xT$ has full lists, constant as $u$ varies
by [alternating shortages](Alternating-Shortages.md#result).
Its distinguishing names are
$U\sqcup\{\alpha,\beta,\xi,\eta\}$.
Write $W_i,W_j$ for the two common internal lists
on removing $i\in x$ and adding $j\in -x$.
Write $\lambda,\mu$ for the gain extras on the
first steps at $xT,-xT$ respectively.

Suppose $\lambda\ne\alpha$. Exclude the at most
one $i$ with $\xi\in W_i$ and the at most one
$j$ with $\alpha\in W_j$. For all remaining
$i,j$, with $y=x-i+j$, the changes along
$xK,xT,yT$ are disjoint. Indeed among the changes
on the first step only $\xi$ could be lost and
only $\alpha$ gained on the second. Thus every
path through their distance-two interval is full
and uses only their changes.

In particular $xK\to yK$ has $s+1$ losses within
$D_u\sqcup W_i+\alpha$. This holds for every $u$,
so its losses are $W_i+\alpha$. Thus steps at $xK$
removing a nonexcluded $i$ and adding a nonexcluded
$j$ or $v$ lose $\alpha$, as do steps removing
any $u$ and adding a nonexcluded $j$. Here we used
[the complete losses](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
on full steps. Including purely exterior steps gives
at least
$$
                 r^2+(n-1)(q-1)+(q-1)>n^2/2
$$
losses of $\alpha$ since $q\ge2r-1$ and $r\ge3$.

Now take the possibly excluded $i$ with $\xi\in W_i$.
Consider $Z=xK-i+v$. If $Z$ retains $\alpha$, its
losses from $xK$ must lie in $D_u\sqcup(W_i-\xi)$.
Indeed any other lost name would still be present
at $xT$ and be lost on $xT\to Z$, which removes
$i$ and has available losses precisely $W_i$.
Varying $u$ gives at most $s-1$ losses from $xK$.

Choose any nonexcluded $j$. Along $xK,xT,yT$ the
only repeated change is $\xi$, hence
$E(xK,yT)=0$. Therefore $z(Z)\le1$. To see this,
the two endpoints of this path have offset one
and differ by $2s$ gains. On the path through
$Z$ the first step gains at most $s$, and the
second at most $s+1-z(Z)$. Thus $xK\to Z$ has
at most as many gains as losses, so its excess is
at most $-2$. This contradicts $E(xK,yT)=0$
since $Z,yT$ are adjacent.

Every departure therefore loses $\alpha$ somewhere.
The [complementary modification](Single-Restoration.md#minimizing-the-sum-of-distances)
contradicts minimality, proving $\lambda=\alpha$.
Likewise $\mu=\beta$.

## Counting common presences

Consequently for every internal neighbor $y$ of $x$,
among the $sr+2$ names originally present at both
starts, $yT,-yT$ have all except $D_u$. Indeed all
names agreeing at $xT,-xT$ stay fixed on either
first internal step. Each repeated loss extra
is regained on its side, and as a gain extra
is absent from the common lists and cannot be
lost on the opposite step.

If there were two short columns, use them with
distinct rows, giving $T,T'$. Then $yT,-yT'$
each have $sn+2$ names, with at least
$s(r-2)+2$ in common. Their distance is $q+2$,
so their excess is at most zero. Complementing one
endpoint gives excess at least three at distance
$r-2$, a contradiction.
