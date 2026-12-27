# A product coloring at the first two thresholds

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Two distances](Opposite-Slices.md#two-distances) ·
[The long interval](Three-Neighbor-Colors.md#one-more-unit) ·
[Two-point descent](Odd-Split.md#a-random-embedding)

## Localization for every order

Suppose there is a saving with $W+3$ colors at demand
$1+e(C)$ on $KG(2n,n-1)$ for nonnegative integral point
weights of sum $W$. Equalize the weights to $s$ by adjoining
stars and take any [monotone complementary extension](Cut-Paths.md#an-integer-inequality-on-every-path).
Write $D$ for Hamming distance of the palettes $P$ on the
middle layer, $d$ for Johnson distance and $E=D-2sd$.
The first distances $r,q$ at which $E$ reaches at least
three and four satisfy
$$
 n\ge 2r+3,\qquad
 n\ge\min\{2r+\lfloor r/2\rfloor-2,\ 3r-10\}.                 \tag{1}
$$
In particular $5r\le2n+5$ for $r\ge16$.

The first inequality follows from the
[three residual colors](Three-Residual-Colors.md#result).
If $q\ge2r-1$, we even have
[$n\ge3r-2$](Three-Neighbor-Colors.md#one-more-unit).
For $q\le2r-2$, put
$$
             p=\lfloor(q-3)/2\rfloor,\qquad \delta=q-2p .
$$
We prove the more precise estimate
$$
          n\ge\min\{2r+p-1,\ 3r-2-2\delta\}.                  \tag{2}
$$
This gives (1) since $\delta\in\{3,4\}$ and $q\ge r+1$.

## The four exceptional names

Write $m=n-q$. We have $m>r$ by
[opposite slices](Opposite-Slices.md#two-distances).
Suppose for now $m\le2r-2$. Choose $X=IK$, $Y=JK$ at distance
$q$ and excess four. Here $I,J,K,V$ partition the points,
with sizes $q,q,m,m$ respectively. The excess at distance
$m$ is at most four by splitting a shortest path into two
pieces of length at most $r-1$.

For every $q$-set $C\subset I\cup J$ of rank
$q-r+1\le |C\cap J|\le r-1$, we have the following simultaneous
description after complementing the two endpoints if needed.

* On $2q$ disjoint lists of $s$ names each, $X,Y,CK$ read
  membership of the corresponding points of $I\cup J$.
* All other readings at $CK$ are independent of $C$. Among
  these names $CK$ differs from $X$ on a fixed pair $U_0$,
  and from $Y$ on a fixed disjoint pair $U_1$.
* $CV$ agrees with $CK$ on the lists and reverses every
  other reading.

Indeed repeat the [endpoint comparison](Opposite-Slices.md#endpoint-lists-at-four-units)
and the [opposite middle comparison](Opposite-Slices.md#two-opposite-middle-choices).
The two upper bounds needed at distance $m$ concern
$1+2u_i+2v_j$ and $2b-1$. Both are odd, so the bound four
still gives $u_i+v_j\le1$ and $b\le2$. The
[separate count](Opposite-Slices.md#equal-losses-and-gains)
forces $b=2$ without identifying $m$. Thus the
[list recovery](Opposite-Slices.md#recovery-of-every-point-list)
applies unchanged. The two pairs are the extra loss and
gain on each side since $P(X)\triangle P(CK)$ is contained
in $P(X)\triangle P(Y)$. Finally $CV$ complements $\bar C K$
where $\bar C$ is the opposite choice in $I\cup J$.

## A second set of exchanges

Suppose there are positive integers $p,e$ with
$$
 \begin{gathered}
  2p+3\le q,\quad q-p+e\le r-1,\quad m-e\le r-1,\\
  e\le p,\quad q-2(p-e)\le m,\quad n-2p-2e<r .
 \end{gathered}                                                \tag{3}
$$
In particular $m\le2r-2$ and rank $p$ is allowed.
Take all sets $Z=C\beta$ at this rank with $\beta$ obtained
from $K$ by exchanging $e$ points for points of $V$.
From $CK$ to $Z$ to $CV$ the two excesses are at most two
each, and the endpoint excess is three. A name changing
twice would cost two extra changes. Thus **every list is
still correct** at $Z$, and the set $G$ of changes from
$CK$ has size $2se+a$ with $a=1$ or $2$.

Both distances $p+e,q-p+e$ to $X,Y$ are below $r$.
Consequently
$$
                 a+2-2|G\cap U_i|\le2 \qquad(i=0,1).
$$
Color $Z$ by one name of $G$ in each pair, breaking ties
arbitrarily. These four colors distinguish any two choices
whose removals and additions are disjoint in each of the
four blocks. Indeed their distance is $d=2p+2e$. Equal
colors would give two shared changes outside the lists, so
$$
       D(Z,Z')\le4sp+4se+4-4=2sd .
$$
But $E(Z,Z')=3-E(Z,(Z')^c)\ge1$ since $n-d<r$.

Match $I,J$ by indices in $[q]$, and similarly $K,V$ by $[m]$.
For each $p$-subset of $[q]$ make its matched exchanges,
then use [two-point descent](Odd-Split.md#a-random-embedding)
$p-e$ times to choose $e$ matched exchanges from
$q-2(p-e)\le m$ indices in the second block. This preserves
disjointness. The four colors therefore color $KG(q,p)$,
contradicting $\chi=q-2p+2\ge5$. This excludes (3).

## Choice of ranks

If (2) fails take its $p$ and put $e=p-q+r-1$. Then
$n\le2r+p-2$ gives $e\ge m-r+1>0$, and $e\le p$.
We have $q-p+e=r-1$ and $q-2(p-e)=2r-q-2<m$.
Finally $2p+2e=2r-2-2\delta$ gives $n-2p-2e<r$ by
the other failed bound in (2). This supplies (3),
a contradiction.
