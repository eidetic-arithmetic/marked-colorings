# Counting the colors of edges on four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Let $G$ be any simple graph on $m$ points, with edges partitioned
into colors. Each color is a star of at most five edges or a
triangle. Give each point a hit count in $\{0,1,2\}$, with total
$r$. On each four-set allow one payment per hit and one per
**distinct color** of its induced edges. Let $F$ be the sum of
the shortfalls below two payments, counting zero at every site
with enough payments. Write $U,V$ for the sets of points with
zero and one hit respectively. Use

* $D=\sum_x(\deg_G(x)-4)_+$,
* $h$ at least the number of colors of edges in $G[U]$,
* $e$ at least the number of edges in $G[U]$ plus the number
  between $U$ and $V$.

For any nonnegative integer prices $L,B,A$,
[`reserve(m, r, L, B, A)`](colored_edges.py) gives a lower
bound on
$$
                         F+LD+Bh+Ae.                         \tag{1}
$$
For example at $m=24$, $r=9$, $h=11$ this gives
$F+40D\ge1362$ using $B=60,A=0$. The
[one-edge bound](thirtytwo.md#one-ordinary-edge-on-a-four-set)
gave 1138 for the same degree price.

## A price per edge and per color

Let $s=|U|$ and $g=E(G[U])$. An individual color with $i$ edges
inside $U$ reaches at most $a_s(i)$ four-sets there. For $s\ge4$
and $1\le i\le\min(5,s-1)$ put
$$
 a_s(i)=\binom{s-1}3-\binom{s-1-i}3 ,
$$
taking the larger of this and $3\binom{s-2}2-2(s-3)$ at $i=3$.
These are the exact counts for a star and a triangle respectively.

Let $Z$ be the part of $F$ on $U$. For nonnegative $t,B$,
$$
  Z+tg+Bh\ \ge\
  \Phi(s,t,B)=
  \max\left\{2P_4(s,t/2),\
   2\binom s4\min\left(1,\min_i\frac{it+B}{a_s(i)}\right)\right\}.   \tag{2}
$$
Use zero for $s<4$. The first bound counts two payments at
independent four-sets, with $P_j(s,x)$ the
[balanced partition minimum](five.md#single-demand-certificates)
of $I_j+xE$. For the second bound, each color costs $it+B$
and each further payment costs one. All $2\binom s4$ demands
must be paid at least at the minimum displayed rate.
Taking $B=0$ recovers the one-edge bound since no color
can serve more than $i\binom{s-2}2$ sites.

## One hit

Put $c=|V|$. For $v\in V$ let $k_v$ count its neighbors in $U$.
The four-sets containing just $v$ and three of its nonneighbors
in $U$ need at least one further payment whenever those three
are independent. The graph on these nonneighbors has at most
$g$ edges. For any $p\ge0$ this gives
$$
              F\ge Z+\sum_{v\in V}P_3(s-k_v,p)-cpg .
$$
Also $2g+\sum_v k_v\le4s+D$ and $g+\sum_v k_v\le e$.
Thus (1) is at least
$$
    \Phi(s,2L+A-cp,B)
      +c\min_{0\le k\le s}\{P_3(s-k,p)+(L+A)k\}-4Ls
$$
for $cp\le2L+A$. Use the best nonnegative bound from integers
$0\le p\le s$, just zero for $c=0$. At $r<m$ minimize over
$s=m-r+j$, $c=r-2j$, $0\le j\le\lfloor r/2\rfloor$, according
to the number of double hits. At $r\ge m$ use zero.
The [checker](colored_edges.py) rounds down in eighths and
then to an integer.

## A single marked point

In a [minimum-mass first failure](heavy.md#theorem) take the
[simple ordinary graph](thirtyfour.md#which-colors-can-close-a-triangle)
of transversal pairs. At a unit mark $y$ use as hits all
crossing pairs with $y$, counted with multiplicity. Each
ordinary point is [hit at most twice](thirtythree.md#zero-or-one-crossing-edge).
Remove all ordinary edges of colors with a crossing group at
$y$. Every removed edge already gives a payment counted by a
hit, since it contains a point of that group. In the remaining
graph take the full color and edge counts for $h,e$. Use $D$
from the original ordinary graph, which only increases (1).
Then $F$ bounds from below the number of memberships needed
outside a color's own forced pairs on the sites through $y$
with no other mark.

For a selected set of $u$ units a class with $a>0$ ordinary
edges and groups at $l$ selected units therefore pays
$(u-l)(B+aA)$ in the sum of (1). A lower bound on $l$ suffices.
A class without ordinary edges pays zero. The same high-degree
term from the [single-mark calculation](thirtythree.md#an-edge-price-paid-out-of-high-degrees)
works throughout.

## Direct checks

Run `leancap-run python3 -B check_colored_edges.py`. For each
simple graph on five points use one partition into allowed
colors and all hit vectors, giving 248,832 checks. The
[script](check_colored_edges.py) also checks 1,368 samples on
6–24 points, counts the individual star and triangle capacities
directly, and compares against the earlier bound at $B=A=0$.
