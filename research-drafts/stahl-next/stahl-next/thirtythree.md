# Extra payments on independent four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 33 cannot be a first failure of the rank-five residue-four
formula. After [the preliminary prices](five.md#single-demand-certificates)
and [the four-mark theorem](four-marks.md#theorem) there are
eighteen profiles. For $d=W-z=0,1,2,3,4$ the support $z$ ranges
from five through $10,9,8,6,5$ respectively.

[At 34](thirtyfour.md#result) a unit mark contributed a price on
all its required memberships and on excess forced by transversal
pairs. We can also count memberships **outside** the extensions
of transversal pairs in their own class. At one end of the degree
range, [low ordinary degrees](thirtysix.md#disjoint-groups-and-individual-endpoints)
can avoid forced excess. At the other end, high ordinary degrees
can avoid these extra payments. Both costs enter one graph minimum.

Run `leancap-run python3 -B thirtythree.py`. The
[77 price rows](thirtythree.txt) have minimum margin $264539753$
at scale $10^6$. It occurs at six unit marks in case 3 with 55
through 59 ordinary edges.

## Zero or one crossing edge

Use the [simple ordinary graph](thirtyfour.md#which-colors-can-close-a-triangle)
$G$ on $m=n-z$ points in a minimum-mass first failure. For a
chosen unit mark $y$, count its crossing edges with multiplicity
over colors. No ordinary vertex occurs more than twice. Otherwise
delete that vertex, $y$ and three colors containing their pair
as a transversal. Neither of the deleted points remains, so all
three classes disappear. The budget decreases by exactly three
since $y$ has weight one. This would be a smaller failure.

Let the total count be $r$, with $q$ ordinary vertices occurring
twice. Use $U$ for the $s=m-r+q$ vertices occurring zero times
and $V$ for the $c=r-2q$ vertices occurring once. Let $F_y$
count memberships outside the forced pairs on sites consisting
of $y$ and four ordinary points. Writing $G[A]$ for the induced
graph on $A$, we have
$$
 F_y\ \ge\ 2 I_4(G[U])+
      \sum_{v\in V} I_3(G[U\setminus N(v)]).                   \tag{1}
$$
Indeed every independent four-set in $U$ needs two such payments.
One with three points in $U$ and just $v$ in $V$ needs at least
one. The two types of site are disjoint.

## An edge price paid out of high degrees

Let $P_j(s,u)$ be the minimum of $I_j+uE$ on simple graphs of
order $s$, computed by [balanced clique partitions](five.md#single-demand-certificates).
Write $D^+=\sum_i(\deg_G i-4)_+$. For a rate $L\ge0$ and prices
$u,p\ge0$ with $2u+cp=2L$, we claim
$$
 F_y+L D^+
 \ \ge\ 2P_4(s,u)+c\,\min_{0\le k\le s}
          \big(P_3(s-k,p)+Lk\big)-4Ls.                       \tag{2}
$$
Put $e=E(G[U])$ and let $k_v$ count the neighbors of $v$ in $U$.
The graph in the term for $v$ in (1) has at most $e$ edges.
Thus the total edge price to deduct on the right is at most
$(2u+cp)e=2Le$. Including the terms $Lk_v$ costs at most
$$
 L\left(2e+\sum_{v\in V} k_v\right)
 \le L\sum_{i\in U}\deg_G i\le L(4s+D^+).
$$
This proves (2). Take the best nonnegative bound over integer
$p=0,\ldots,\min(s,\lfloor2L/c\rfloor)$, using only $p=0$ if
$c=0$. For $r<m$ take the minimum over $0\le q\le\lfloor r/2\rfloor$.
For $r\ge m$ use zero. Call the result $R(m,r,L)$.

## Repeated pure exceptions

Every purely marked exception here contains a unit, since $d\le4$.
There are at most two copies at ordinary centers. At a common
center this follows from the crossing-edge multiplicity just
proved. With more than one center use the
[palette inclusion](thirtyfive.md#copies-of-one-exception) at a
unit of the exception. At each center there is at most one copy
elsewhere. This excludes three or more copies in total.

For support five there is only one possible pure exception.
Through support nine all pure exceptions intersect, so there
are at most [four distinct ones](thirtyfive.md#four-distinct-intersecting-exceptions).
In general each mark lies in at most four distinct exceptions.
Thus the total number of pure classes is at most two for $z=5$,
eight for $6\le z\le9$, and $2\lfloor4z/5\rfloor$ otherwise.

## Replay

Start with the [order-34 prices](thirtyfour.md#replay) through
the triangle prices $a,c$. Insert the pure-class discount,
used only in case 0 with the preceding limit, then the number
of pairs $(L,w)$ and those pairs, before the triples pricing the
ordinary graph. Every price is nonnegative. On each of the
$z-d$ selected unit layers charge an additional $\sum w$ per
membership counted by $F_y$, with $Y_1+\sum w\le S$. For a class
with a marked transversal pair the maximum for its unforced
members becomes $\max(Y_1+\sum w,Y_2,\ldots,Y_5)$. The forced
pairs themselves still pay the original prices.

By (2) subtract $\sum w R(m,r,L)$ inside each maximum computing
the [unit rebate](thirtyfive.md#identical-singleton-groups), both
with and without identical singleton groups. It depends only on
the group sizes. The previous tail truncation still applies since
this credit is zero at and beyond $m$. Deduct $H D^+$ from the
required graph bill with $H=(z-d)\sum wL$. Using
$$
            D^+=2E-4m+\sum_i(4-\deg_G i)_+
$$
this lowers the edge coefficient by $2H$, increases the
shortfall penalty by $H$ and adds $4mH$ to the required total.
The [nonneighbor bound](thirtyfour.md#a-recursion-on-nonneighbors)
allows either sign on the final edge coefficient, which enters
only after summing the local inequalities.

The [integer checker](thirtythree.py) covers each case by
consecutive edge intervals as before. The extra allowance for a
third pure copy in [the older bills](thirtyfour.py) is harmless
in cases 1 through 6. It only increases the maximum. For a
[direct check](check_nonforced.py) of (1) and (2), run
`leancap-run python3 -B check_nonforced.py`. It enumerates
the four-sets on 1,386 sampled graphs with crossing counts,
including repeated points and the truncation boundary.
