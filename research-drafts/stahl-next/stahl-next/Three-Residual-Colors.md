# Three colors from the first four-unit interval

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Two thresholds](Opposite-Slices.md) · [Exterior parity](Exterior-Parity.md) ·
[The next boundary](Double-Boundary.md)

## Result

Use the [actual marked setting](Opposite-Slices.md#two-distances),
with equalized weight $s$ and complementary monotone extension.
Write $r,q$ for the first distances with excess at least three
and four, respectively. Then
$$
                       q\ge2r-1\quad\Longrightarrow\quad n\ge3r-3 .
                                                               \tag{1}
$$
In particular **$n=2r+2$ is impossible for $r\ge6$**, by
[the threshold gap](Double-Boundary.md#the-first-gap-at-the-next-boundary).
Thus, using [the previous bound](Odd-First.md#the-bound-in-every-parity)
and the prices through [$n=11$](Four-Exchanges.md#the-price)
and [$n=12$](Twelve-Signs.md) via the [path bound](Cut-Paths.md#an-integer-inequality-on-every-path), every saving has
$n\ge2r+3$.

Suppose $q\ge2r-1$ and $n\le3r-4$. Put $m=n-q$, so
$1\le m\le r-3$. By [exterior parity](Exterior-Parity.md#a-parity-test-on-a-single-product-of-johnson-graphs)
we have $E\ge-1$ on **all** pairs. The
[offset argument](Defect-Fans.md#the-offsets) therefore puts
every $z(W)=|P(W)|-sn-1$ in $\{0,1\}$.

## The lists and four remaining names

Choose $X=IK$, $Y=JK$ at distance $q$ and excess four,
with disjoint $I,J,K$ and $|I|=|J|=q$, $|K|=m$. By even
distance the offsets at $X,Y$ agree. Complement both if
necessary so they are one.

We spell out the [endpoint argument](Opposite-Slices.md#endpoint-lists-at-four-units)
here because the lengths of the two intervals matter.
Write $U=P(X)\triangle P(Y)$. The steps to $X-i+j$ and
$Y-j+i$ for $i\in I,j\in J$ have change sets $S_{ij},T_{ij}$
of size $2s+1$ inside $U$, by the bound of three on the
remaining $q-1$ exchanges. For $i\ne l,j\ne h$ we have
$S_{ij}\cap T_{lh}=\varnothing$, since the two vertices are
at distance $q-2$ with excess $2+2|S_{ij}\cap T_{lh}|$.
Also
$$
                     |S_{ij}\triangle T_{ij}|\le3
$$
by comparing $X-i+j,(Y-j+i)^c$ at distance $m<r$.
Indeed their excess equals $|S_{ij}\triangle T_{ij}|-1$.

Thus the [signed endpoint lists](Signed-Intervals.md#an-additive-array-of-exterior-distances)
have all common sizes $s$. In detail, at $X$ the complete
loss and gain lists have sizes $s+1,s$ and at $Y$ the
reverse gain and loss lists have sizes $s,s+1$. Their
common parts on each index are disjoint, of size at most
$s$ per index and in total at least $2s$ per cell by
the last inequality and parity. Denote the common lists
by $A_i,B_j$ respectively. The extra loss in every row at
$X$ is the same name $L$, since the two first vertices
in different rows in a single column already differ on
$2s$ names. Similarly the extra loss at $Y$ is a name $R$.
Hence
$$
 S_{ij}=A_i\sqcup B_j\sqcup\{L\},\qquad
 T_{ij}=A_i\sqcup B_j\sqcup\{R\}.
$$
There is one further name on each side of $U$, say $P_0,Q_0$.
Thus the names of $U$ present at $X$ are the $A_i$ and
$L,P_0$, and those present at $Y$ are the $B_j$ and $R,Q_0$.

## Initial ranks

Write $W=X-I'+J'$ for $I'\subset I$, $J'\subset J$ with
$1\le p=|I'|=|J'|\le r-1$. A list is correct when it is present
exactly for a point in $W$. Let $H(W)$ be the set of the four
remaining names present. We claim the following description.

* All names outside $U$ agree with $X$.
* Every $A_i$ is correct and
  $H(W)$ is one of $\{P_0\},\{P_0,Q_0\},\{P_0,R\}$.
* The $B_j$ are correct except possibly for one missing name
  in a list with $j\in J'$ or one surplus name in a list with
  $j\notin J'$. The latter possibility requires $p+1\le m$.

Put $F=P(X)\triangle P(W)$ and $e=E(X,W)$. We have $e\le2$
and $E(W,Y)\le3$, so $F\subseteq U$, $e\in\{1,2\}$ and
$E(W,Y)=4-e$. At $p=1$ the description follows from $S_{ij}$.
Below take $p\ge2$ and use induction on $p$.

For $i\in I',j\in J'$ the comparison to $X-i+j$ at distance
$p-1$ gives
$$
        e-1+2|S_{ij}\setminus F|\le2 .                        \tag{2}
$$
For $i\notin I',j\notin J'$ in the respective pools,
the comparison to $Y-j+i$ at distance $q-p-1$ gives
$$
        3-e+2|T_{ij}\cap F|\le3 .                              \tag{3}
$$

If $e=2$, all selected $A_i,B_j$ and $L$ change by (2).
Since $W$ has the offset of $X$, exactly $sp+1$ losses
and $sp+1$ gains occur. Thus $P_0$ stays, and the only
further change is the gain of $Q_0,R$ or an unselected
$B_j$ name. In the last case take any unselected $i$ and
compare with $X-i+j$. At distance $p+1$ the excess is
$2+1-2|S_{ij}\cap F|\le-1$, since $L$ and this name both
change. This requires $p+1\le m$ by complementation and
minimality of $q$.

If $e=1$, all unselected lists are correct and $R$ stays
absent by (3). The losses and gains number $sp+1$ and $sp$,
since $W$ now has offset zero. When $L$ stays, (2) gives
correct selected lists and $H(W)=\{L\}$. When $L$ is lost,
a surplus on a selected $A_i$ is possible only if $P_0$
is also lost, and then there is just one such surplus.
Likewise a missing name on a selected $B_j$ is possible
exactly when $Q_0$ is gained, and then there is just one.
Both errors together contradict (2) using their two indices.

This leaves just two unwanted cases. One has $H(W)=\{L\}$
and correct lists. The other has $H(W)=\varnothing$ and
one surplus on a selected $A_i$. Choose $a\in I'$ different
from that $i$ in the second case. For each $b\in J'$ consider
the predecessor $W_b=W+a-b$. By induction $P_0$ is present
there and $L$ is absent. In the first case the edge to $W$
therefore spends at least two changes on the four names.
In the second it spends at least one there and one on the
erroneous $A_i$ outside the moving lists. Since the edge costs
at most $2s+1$, in either case the lists for $a,b$ must cost
less than $2s$. Thus $W_b$ has a surplus on $B_b$, and by
the $e=2$ case has $H(W_b)=\{P_0\}$, with every other list
correct. For distinct $b,c\in J'$ the adjacent $W_b,W_c$
now differ in only $2s-2$ places, impossible by exterior
parity. This proves the description.

## A Kneser coloring

Match the points of $I,J$ bijectively using the same index
set $[q]$. Adjoin one dummy index. For each $(r-1)$-subset
of these $q+1$ indices make the matched exchanges indicated
by its real indices, ignoring the dummy. The rank $p$ is
$r-1$ or $r-2$, so **no surplus is possible** since $m\le r-3$.

Color this subset by $H(W)$, using the three possibilities
above. Disjoint subsets have disjoint exchange supports and
the two ranks add to $d\ge 2r-3$, their Johnson distance.
If their colors agree, the lists give distance at most $2sd$:
any missing name belongs to a selected $B_j$, absent on the
other side as well. No other name changes. But $n-d\le r-1$,
so complementation requires $E\ge1$.

We have obtained a three-coloring of $KG(q+1,r-1)$. By the
Kneser chromatic theorem this requires $q+1-2(r-1)+2\ge4$
colors, a contradiction.
