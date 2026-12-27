# A common boundary value even at the one-plus-four split

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Forced gains](Five-Boundary-Drops.md#the-boundary-theorem) ·
[The earlier strict rank](Five-Crossing-Columns.md#common-realization-on-the-outer-ranks) ·
[Exterior order](Five-Exterior-Order.md#theorem)

## Result

In the [boundary setting](Five-Boundary-Drops.md#the-boundary-theorem)
assume
$$
                      p=t-q=r-1,\qquad m=n-t<r
$$
and that the common loss rows are full. Thus $r\ge3$ and
$t=q+r-1\ge2r$. No restriction on the gain columns or
minimization is required.

For each $p$-set $T$ of $J$ there are canonical sets
$C_G(T),C_F(T)$ of size $sp+1$ with the following
properties.

1. For **every** departure set $S$, the actual gain $G(S,T)$
   from $X$ is $C_G(T)$ or is obtained by deleting one name
   from it. A deletion is possible only at excess one from
   $X$. The same holds for $F$ at $Z$.
2. The forced sets $G^*(S,T),F^*(S,T)$ from the boundary
   theorem are exactly $C_G(T),C_F(T)$ for all $S$.
3. **For all disjoint arrival sets** $T,T'$,
   $C_G(T)\cap C_F(T')=\varnothing$. In particular actual
   gains on those two sides cannot meet, even if the two
   departure sets coincide.

In fact we recover [the entire pair of point lists](#the-missing-diagonal)
and then obtain a contradiction. Thus **every shortest
five-unit interval in this range must have a short loss
row** in the stated orientation.

We prove a rigidity result on the rank immediately inside
the boundary. A shortened exchange there determines the
readings at both ends **for all departure sets at once**.

## What shortening forces

Use the [gain sets on the next rank](Five-Boundary-Drops.md#one-more-rank-removes-the-dependence-on-departures).
For an $r$-set $C$ of arrivals and any $r$-set $B$ of
departures the palette is
$$
              U+A_{I-B}+R+P+G_1(C)
$$
with at most one name omitted from $A_{I-B}+R+P$.
There is no omission at excess two from $X$, and one
at excess three. The set $G_1(C)$ has size $sr+1$.

Call two adjacent arrival sets $C,C'$ shortened if
$$
                        |G_1(C)-G_1(C')|<s.
$$
The following two statements hold for a shortened edge.

* The palettes for these two arrival sets have all $I$
  lists correct. Their remaining readings on $R,P$ are
  independent of $B$. One is $RP$, the other $R$ or $P$.
* $|G_1(C)-G_1(C')|=s-1$.

Indeed at distance greater than $m$ the excess is at least
$-1$ by complementing and using minimality of $t$. If a
name on a retained $I$ point $i$ is missing at $B,C$, use
$B',C'$ with $B'$ disjoint from $B$ and containing $i$.
This is possible since $t\ge2r$. Against the two displayed
palettes before omissions the actual distance loses one
at $i$ and can gain at most one elsewhere. But the displayed
palettes already have excess at most $-2$ at distance
$r+1>m$. This proves correctness on $I$, in both orders.

Order the three readings by
$$
                              R,\quad RP,\quad P .
$$
Write $u(B),v(B)$ for the respective indices at $C,C'$.
Each changes by at most one on an exchange of departures,
since the $I$ lists already cost $2s$. At the **same**
departure set the two readings cannot be the two extremes.
Indeed in that case both have excess three. Take a common
predecessor with arrivals $C\cap C'$ and departures $B-i$
for some $i\in B$. Both final steps are full and remove
the same point $i$. They must have identical loss lists
by [saturation](Signed-Intervals.md#separation-by-the-departing-and-arriving-points),
whereas one loses $P$ and the other $R$ in addition to
$A_i$.

## An order across distant departures

Call $B,B'$ far when $|B\cap B'|\le1$. At far pairs
$$
                               u(B)\ne v(B').
$$
Indeed equality would give excess at most $-2$ at
distance at least $r>m$. The graph on ordered far pairs,
changing one entry by one Johnson exchange at a time
and staying far, is connected. With $B$ fixed one can
move to disjointness and between all disjoint partners.
To change $B$ by one point start with a disjoint partner.
After the change the intersection has size at most one.

Thus the strict order is the same on every far pair,
since either index changes by at most one per move.
Say $u(B)>v(B')$. Then $u$ only uses $2,3$ and $v$
only $1,2$. They cannot both be two at the same $B$,
since any far partner would then use both extremes,
which we just excluded. Thus the possibilities at the
same $B$ are
$$
                           (2,1),\quad (3,2).
$$
Two far sets cannot use different possibilities, by
strictness. The graph on $B$ with far edges is itself
connected. In fact neighboring Johnson sets have a common
far partner by taking one disjoint from the first.
This proves the asserted constancy. The remaining
distance on the two readings is now one even at far
departures, forcing the gain difference to have size
at least $s-1$. This proves both statements.

## Recovering the extra name

Fix $T$ of size $p$. Recall
$$
                         C_G(T)=\bigcap_{j\in J-T}G_1(T+j).
$$
It contains every $G(S,T)$. It has size at most $sp+1$,
since otherwise all pairs among the $q$ arrival sets
$T+j$ are shortened. This is impossible even for three,
as each shortened pair must have one end of excess two
and one of excess three at fixed departures.

In fact **$|C_G(T)|=sp+1$ always**. It remains to treat
the case that every $G(S,T)$ is small. Fix such a vertex
$x$. Every extension by one exchange has excess two
from $X$. Thus no pair among $T+j$ is shortened, since
the same departure extension can be used for both.
For $j\in J-T$ let
$$
                        W_j=G_1(T+j)-G(S,T).
$$
These sets have size $s+1$ and any two meet in exactly
one name. They are the first gain lists from $x$ on
the shortest four-unit interval $x,Y$. As
$n-q=m+p\le2r-2$, the [four-unit comparison](Opposite-Slices.md#endpoint-lists-at-four-units)
gives common parts of size at least $s-1$ with the first
losses at $Y$, by the odd excess bound three at distance
$n-q$. Such common names cannot occur at any other
index. Removing the common parts leaves sets of size
one or two with the same pairwise intersections. They
must have a common name. Otherwise they are the three
edges of a triangle, without repetitions since intersections
have size one, whereas $q\ge4$. This proves the size claim.

The same proof applies to $C_F(T)$. Large actual values
therefore equal the corresponding intersection and the
[forced values](Five-Boundary-Drops.md#one-more-rank-removes-the-dependence-on-departures)
at small vertices do so as well. Using any disjoint
departures in the [boundary theorem](Five-Boundary-Drops.md#the-boundary-theorem)
proves disjointness for arbitrary disjoint arrivals.

## The missing diagonal

There are disjoint lists $N_j$ of size $s$ and two names
$Q,W$ partitioning $N$ such that at the two successive ranks
$$
 \begin{array}{ll}
       C_G(T)=N_T+Q, & C_F(T)=N_T+W,\\
       G_1(C)=N_C+Q, & F_1(C)=N_C+W .
 \end{array}                                                    \tag{1}
$$
Here $N_T$ denotes the union over $T$.

For adjacent $T,T'$, both $C_G$ sets lie in $G_1(T\cup T')$,
of size $sr+1$. They therefore lose at most $s$ names per
exchange, and likewise for $C_F$. By moving to disjointness,
$$
                  |C_G(T)\cap C_F(T')|\le s|T\cap T'| .
$$
Write $c=|C_G(T)\cap C_F(T)|$. At the two opposite
positions $X-S+T,Y-T+S$ of rank $p$ from the ends,
put $\alpha=|G(S,T)|-sp$, $\beta=|F(S,T)|-sp$.
Their excess by the [boundary formulas](Five-Boundary-Drops.md#two-adjacent-ranks)
is
$$
              3-\alpha-\beta+
                2\big(|G(S,T)\cap F(S,T)|-sp\big)\ge1 ,
$$
since their distance is $t$ and $m<r$.
Thus $c\ge sp-1$ and $c=sp-1$ requires all values on
both sides to be small.

Suppose this happens. For each $j\in J-T$ put
$$
               U_j=G_1(T+j)-C_G(T),\qquad
               V_j=F_1(T+j)-C_F(T).
$$
All these sets have size $s$. The $U_j$ are pairwise
disjoint, since no pair of extensions is shortened by
the small predecessor. The same holds for the $V_j$.
At opposite positions with arrivals $T+j$ each side
has excess two from its start, with no omission in the
displayed palette at rank $r$. Hence the same opposite
comparison gives
$$
                  |G_1(T+j)\cap F_1(T+j)|\ge sr.
$$
Yet this is at most $c+s+|U_j\cap C_F(T)|$, by adding
$U_j$ first and then $V_j$. Thus every $U_j$ must
meet $C_F(T)-C_G(T)$, of size two, impossible for
$q\ge4$ disjoint sets.

We have proved $c=sp$. Now the
[opposite-overlap proof](Five-Crossing-Columns.md#every-opposite-overlap-is-determined)
applies exactly. Each $C_G(T')$ differs from $C_F(T')$ by
one replacement. The exchange bound gives
$|C_G(T)\cap C_G(T')|\ge s|T\cap T'|+1$,
so the upper bound on cross intersections is attained.
Then the two exchange vectors have inner product $2s$
and squared norms at most $2s$, hence are equal.
The [linear slice calculation](Five-Crossing-Columns.md#common-realization-on-the-outer-ranks)
gives the first row of (1) since $p\ge2$ and $t>2p$.
The second follows by taking unions over all $p$-subsets
of $C$ and using the exact sizes at rank $r$.

## Choosing the comparison rank after seeing the vertex

We finish by ruling out the hypothesized interval. Work
throughout the closed band $r\le a\le t-r$. At each
position $x=X-B+C$ in it the two excesses $e_x,f_x$
are two and three in some order. Use the
[two comparisons](Five-Strict-Sum.md#the-two-comparisons).
Here is the new choice that permits **all** of them.

From $X$, choose any two $p$-sets of departures and
arrivals, both contained in $B,C$ or both disjoint
from $B,C$. We may require up to two specified points
in each of the chosen sets. We need a test vertex
of excess two from $X$ with exact reading
$$
                   U+A_{I-S}+N_T+R+P+Q                         \tag{2}
$$
at the chosen moves $S,T$. If the value is large we
already have it. If it is small, **extend by one
departure and one arrival**, preserving containment or
disjointness. This is possible in both cases since each
pool has at least $r=p+1$ points available. The extension
has excess two and (2) holds there by (1). The same
choice from $Z$ gives after complementation the required
test from $Y$, with exact reading $RQ$ on the five names.

For contained moves the remaining distance is below $q$,
so at most one test change can be undone since
$e_x-2+2c\le3$ for $c$ undos. For disjoint moves the
distance is at least $r+p>n-q=m+p$, so shared changes
number at most two since $0\le e_x+2-2c$ there.
Both bounds hold also from $Y$. All specified points
are retained in the test when it is extended.

Thus inequalities (2) and (3) of the
[strict-sum calculation](Five-Strict-Sum.md#the-two-comparisons)
hold verbatim, with the same meanings of its error counts.
In particular the [exclusion of every $I$ error](Five-Strict-Sum.md#four-clean-readings)
applies. It uses the first-change rule at excess three,
and an exchange within $J$ stays inside this band.
Exchanging within $I$ then forces offset one at $e_x=2$
and zero at $e_x=3$.

Start the propagation of $Q,N_C$ at rank **$r$**, where
(1) supplies them even at excess three. At a first failure
choose a predecessor already containing the name, which
is possible by making the last arrival away from its
point. The loss forces predecessor excess three, hence
offset zero. Losing the departing $I$ list as well would
exceed capacity. Reversal gives absence of $W,N_{J-C}$
throughout. The four clean readings are consequently
$$
                         LRQ,\quad RQ,\quad RPQ,\quad PQ.
$$
As in the [opposite orders argument](Five-Strict-Sum.md#opposite-orders),
the readings at opposite positions differ since $m<r$,
and a direct reversal on an edge contradicts
[simultaneous freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction).
The band is connected and invariant under internal
complementation, including when $t=2r$ and it consists
of a single rank. The order must reverse somewhere, a
contradiction.
