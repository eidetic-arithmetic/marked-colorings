# Forced names when the outer rank reaches the four-unit threshold

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[First five units](First-Five-Units.md#a-zero-on-the-exterior) ·
[Isolated drops](Five-Crossing-Columns.md#a-drop-isolates-both-ends) ·
[Threshold gap](Five-Exterior-Order.md#theorem)

## The boundary theorem

Use any complementary monotone extension in the
[actual marked setting](Opposite-Slices.md#two-distances),
equalized to $s$. Let $r,q,t$ be the first three-, four-
and five-unit distances. Put
$$
                          p=t-q<r.
$$
Thus $1\le p\le r-1$ and $t-2p=q-p\ge2$.
Consider any shortest five-unit interval with
$X=IK,\ Y=JK,\ Z=Y^c=IV$ and $X,Z$ high.
Suppose **all common loss rows are full**.
No assumption on gain columns or minimization is needed.

For $p$-sets $S\subset I$, $T\subset J$, let $G(S,T)$
denote the names gained from $X$ at $X-S+T$ and
$F(S,T)$ the names gained from $Z$ at $Z-S+T$.
Each of these sets has size $sp$ or $sp+1$.
They may depend on $S$.

**If $T,T'$ are disjoint, then**
$$
              |S\cap S'|\le2\quad\Longrightarrow\quad
                    G(S,T)\cap F(S',T')=\varnothing .           \tag{1}
$$
In particular any remaining common name on disjoint
arrival sets would give two families of departure sets
with at least **three common points across every pair**.

Here is the stronger local version used in the proof.
At a small value of $G$, add all names gained from $X$
at **every** extension of $X-S+T$ by one further exchange
toward $Y$. At a large value leave $G$ unchanged.
Call the resulting set $G^*(S,T)$. Define $F^*$ from
$Z$ toward $X^c$ in the same way. Then
$$
       S\cap S'=T\cap T'=\varnothing\quad\Longrightarrow\quad
                 G^*(S,T)\cap F^*(S',T')=\varnothing .         \tag{2}
$$
The change from the [earlier crossing theorem](Five-Crossing-Columns.md#result)
is that the far distance now **equals** $q$. The split
of five units at a boundary vertex can be $1+4$ or
$2+3$, and even a single gain need not occur everywhere
on its rank.

## Two adjacent ranks

Use the [full row notation](Five-Crossing-Columns.md#the-two-outer-ranks)
$$
     P(X)=U+A_I+L+R+P,\qquad P(Y)=U+N,\qquad |N|=st+2 .
$$
Here $A_i$ are disjoint lists of size $s$ and subscripts
on them denote unions. First losses from $X,Z$ are
$A_i+L,A_i+R$, respectively. Write $a$ for rank, the
number of points of $J$ present at the current choice $x$.
Put $e_x=E(X,x)$ and $f_x=E(Y,x)$.

At $a=p$ we have $e_x\le2$ and $f_x\le4$, and at
$p<a<t-p$ both are at most three. Thus $e_x+f_x=5$
throughout these ranks, since this sum is five plus
twice the number of changed constant names. Every first
change on the way to $x$ from $X$ has occurred if
$e_x=3$ or if $e_x=2$ and $a\le p+1$. Otherwise the
remaining excess would be at least $e_x+1$ at distance
$a-1$, impossible. Likewise at $f_x\ge3$ every first
change toward $x$ from $Y$ has occurred.

At ranks $p,p+1$ with $e_x=2$ the $I$ lists are thus
exact, $L$ absent and $R$ present. On exchanging a retained
$I$ point with an omitted one, the new vertex omits all
names on its newly departed list if it has excess at least
two from $X$. At rank $p+1$ this always holds. Thus there
$z(x)\ge0$ by the loss capacity. Since at least $sa+1$
names have been lost from $X$, $z(x)\le1$, and parity
forces $z(x)=1$. Hence the name $P$ is present as well.

Now if $a=p$ and $e_x=1$, every extension $y$ by one
rank has $e_y=2$ and the step is full. Hence $z(x)=0$.
All retained $I$ lists and $R$ are present by $f_x=4$.
The step to $y$ loses the full departing $I$ list, using
all available losses. Thus the already departed lists
and $L$ are absent at $x$ too. With offset zero and
excess one, exactly $sp+1$ names have been lost, so $P$
is present. This also justifies the same $I$ exchange
argument for $e_x=2$ at rank $p$.

In summary at rank $p$ we have
$$
 \begin{aligned}
    P(X-S+T)&=U+A_{I-S}+R+P+G(S,T),\\
       |G(S,T)|&=sp+e_x-1,\qquad z(x)=e_x-1 .
 \end{aligned}                                                   \tag{3}
$$
By complementation $P(Y-T'+S')=U+A_{S'}+R+(N\setminus F(S',T'))$.
No gain at rank $p$ can be lost on an extension to $p+1$,
since a loss would force $e_y\le e_x-1\le1$.

## Moving the departure set

For every $p$-set $S_0$ equal or adjacent to $S$ we have
$$
                         G(S,T)\subseteq G^*(S_0,T).             \tag{4}
$$
Indeed if $G(S,T)$ contains a name $Q$ missing on the
neighbor, the exchange loses an entire $I$ list as well
as $Q$. By (3) the original vertex is high, the step
full and its neighbor low. Put $S\cup S_0=S_0+h$.
At each arrival $j\in J-T$ the extension by removing
$h$ and adding $j$ from the neighbor is also an extension
of the original vertex. Thus it has $Q$. All these
extensions from the low neighbor are full steps.
Their gains for arrival $j$ are independent of the
departure by [saturation](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
This proves (4), and the analogous assertion for $F$.

If $|S\cap S'|\le2$, move at most one point of each
departure set to make them disjoint, using fresh points
since $t\ge2p+2$. Thus (2) implies (1).

## Comparisons inside a fixed interval

Suppose a name $Q$ contradicts (2). It belongs to $N$.
Use only vertices with departure set $B$ and arrival
set $C$ satisfying
$$
       S\subseteq B\subseteq I-S',\qquad T\subseteq C\subseteq J-T',
                         \qquad |B|=|C|=a .
$$
At every such vertex of rank $p+1$ the name $Q$ is
present. At every such vertex of rank $t-p-1$ it is
absent. Indeed the latter statement is the former
for the other start after complementation. This already
contradicts $t-2p=2$.

At each strictly interior rank $p<a<t-p$ the following
implications hold.

* If $Q$ is absent then every departed $I$ list is absent.
* If $Q$ is present then every retained $I$ list is present.

To see the first fix $i\in B$. Find a vertex $w$ on a
shortest path from $X$ to $x$ at rank $p$ or $p+1$,
of excess at most two from $X$, where $Q$ is present
and $A_i$ absent. If the starting value at $S,T$ is
small, take an extension of it removing $i$ if necessary.
For a large starting value and $i\in S$ use the start
itself. In the remaining case replace one member of $S$
by $i$. If the new value is large, the gains are unchanged
by (3) and the equal offsets, so use this new vertex.
If it is small, take a common extension of both vertices
with departure set $S+i$ and arrival set $T+j$ for
$j\in C-T$. This has excess two by its low predecessor,
and still has $Q$ by its high predecessor.

For $c$ changes from $X$ to $w$ undone at $x$ we have
$$
                        e_x-e_w+2c=E(w,x)\le3 .
$$
Since $e_x\ge2$, at most one change is undone. It is
already $Q$, proving the first implication. Applying
this proof from $Z$ after complementation proves the
second.

## Counting only the free departures

Fix an increasing chain of arrival sets from $T$ to
$J-T'$. Use a uniform random ordering of the $d=t-2p$
points in $I-(S\cup S')$ for the departures from $S$
to $I-S'$. Every path must lose $Q$ on some step
$x\to y$ between strictly interior ranks.

As in the [drop calculation](Five-Crossing-Columns.md#a-drop-isolates-both-ends),
$2\le e_y\le e_x+1-2$ forces a full step with
$e_x=f_y=3$. The first-change rules and the two
implications above make all $I$ lists correct at
both vertices. The step loses a full $I$ list and
$Q$, giving $z(x)\ge1$. Parity improves this to
$z(x)\ge2$ and thus $z(y)\le-1$.

At the rank of $x$ all its neighbors exchanging two free
$I$ points lack $Q$. Otherwise such a neighbor has the
newly retained list, violating the gain capacity at $x$.
Dually all such neighbors of $y$ have $Q$, by its loss
capacity. This is why the randomization can use just
the remaining $d$ points even when the gains depend on
the original departure set.

At $a=p+j$, $1\le j\le d-2$, the possible sources form
an independent set on the $j$-subsets of the $d$ free
points. Their lower shadows are disjoint, so they occupy
at most the fraction $1/(d-j+1)$. At each there is at
most one possible next departure giving a drop, since
the targets would be adjacent. Thus the expected number
of drops is at most
$$
       \sum_{j=1}^{d-2}\frac{1}{(d-j+1)(d-j)}
                              =\frac12-\frac1d<1 .
$$
This contradicts the required drop and proves (2).

## One more rank removes the dependence on departures

For every $(p+1)$-set $C$ in $J$, the gain set from $X$
at $X-B+C$ is **independent of the $(p+1)$-set $B$ in $I$**.
Write it $G_1(C)$. We have
$$
                  |G_1(C)|=s(p+1)+1,\qquad
                  |G_1(C)-G_1(C')|\le s\,d(C,C') .            \tag{5}
$$
The same holds at $Z$ with gain sets $F_1$.
This conclusion uses neither (1) nor (2).

Indeed the count for $e=2$ was proved above. If $e=3$,
every predecessor at rank $p$ must have excess two from
$X$, and the last step is full with no undo. As its source
is high, it gains $s$ and loses $s+1$ names. Thus the
gain count is again $s(p+1)+1$. The additional loss,
beyond the required $A_B+L$, is **one** name of
$A_{I-B}+R+P$.

For a vertex $y$ of this latter type, consider restoring
any $i\in B$. On the step back toward $X$ restoring it
and removing a point of $C$, the complete gain list at
$y$ is used. It consists of $A_i$ and the additional loss.
In particular **no gain in $N$ is available on restoring
$i$**, even when the departure is another $I$ point.
Hence on exchanging within $I$ the set in $N$ stays fixed,
by equality of its sizes. If both vertices have excess
two, the $I$ lists are exact and use $2s$ changes, again
forcing this set to stay fixed. Connectivity proves
independence. For exchanges within $J$ the two gain sets
have equal size, so the edge bound gives (5).

For each $p$-set $T$ define
$$
                        C_G(T)=\bigcap_{j\notin T}G_1(T+j)
$$
where $j$ ranges over $J-T$. Define $C_F$ in the same way.
Every $G(S,T)$ is contained in $C_G(T)$. At **every**
small value we have $G^*(S,T)=C_G(T)$. In particular
a small value remembers even the names appearing at
distant large values of $G$ on that same arrival set.

## A remaining overlap requires two different large values

Suppose $T,T'$ are disjoint and a name $Q$ occurs in
both $G(S,T)$ and $F(S',T')$ for some departures.
Then on **each** side there are at least two distinct
large values and a unique small value, and $Q$ occurs
only as an extra at large values.

Indeed $Q$ belongs to both intersections $C_G(T),C_F(T')$.
Thus by (2) every departure set on the first side disjoint
from $S'$ has a large value omitting $Q$. Every small value
on this side is contained in every large one. To see this,
compare them at fixed $T$. Their distance on the departure
sets is at most $p<r$ and the $I$ lists pay the full
baseline, so the two gain sets differ on at most two
names. With sizes differing by one they must be nested.
Thus the occurrence of $Q$ is at a second large value.
Some small value must intervene between the two large
values by connectivity and (3). It is their intersection
by the size count. Apply the same reasoning at the other
start.

If additionally $n-q\le2r-2$, there are **exactly two**
large values on either side. Write them on the first side
as $B+Q,B+H$ with $B$ the small value. Then for every
$j\notin T$,
$$
        G_1(T+j)=B+Q+H+D_j,\qquad |D_j|=s-1,
$$
where the $D_j$ are pairwise disjoint sublists of the
first gains at $Z$ on arrival $j$.

In fact take a small vertex $x$ at $T$. Its interval
to $Y$ is a shortest four-unit interval, with both
offsets zero. A first gain on arrival $j$ has size
$s+1$ and equals $G_1(T+j)-B$. Its common part with
the first loss at $Y$ on removing $j$ has size at least
$s-1$ by the [four-unit array](Opposite-Slices.md#endpoint-lists-at-four-units),
since odd excess is at most three at distance $n-q$
by splitting into two distances less than $r$.
Every extra from a large value belongs to **all** these
gain lists, so is excluded from every common part by
off-column disjointness. There is room for just two.
This proves the assertion.
