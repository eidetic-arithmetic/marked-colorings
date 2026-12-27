# No gain and opposite loss on disjoint sets of columns

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Endpoint arrays](First-Five-Units.md#a-zero-on-the-exterior) ·
[Loss rows](Five-One-Row.md#result) ·
[Repeated names](Three-Repeated-Names.md#closer-to-the-end-there-are-at-most-two)

## Result

Consider a shortest interval of excess five in the
[actual marked setting](Opposite-Slices.md#two-distances).
Use the high starts $X=IK,Z=IV$, low end $Y=JK=Z^c$,
equalized weight $s$, first distances $r,q,t$ for three,
four and five units, and $m=n-t$. Suppose all the common
loss lists are full. Choose an integer $p$ with
$$
              2\le p<r,\qquad p<t/2,\qquad t-p<q .
$$
In particular these hypotheses hold at $p=r-1$ when
$q+r=n$ in a minimizing extension, by the
[loss row theorem](Five-One-Row.md#result) and the
[bound at the last distance](Last-Five-Bound.md#theorem).

For a $p$-subset $T$ of $J$ write $G(T)$ for the names
gained from $X$ by inserting $T$ and removing any $p$
points of $I$. Write $F(T)$ for the corresponding gains
from $Z$, equivalently the losses from $Y$ on removing $T$
and inserting any $p$ points of $I$. These sets depend
only on $T$ and have size $sp+1$ inside the same $st+2$
names. Then
$$
                  T\cap T'=\varnothing
               \quad\Longrightarrow\quad
                  G(T)\cap F(T')=\varnothing .                 \tag{1}
$$
In particular (1) treats the extra names first detected
at rank $p$, even if all first gain lists are short in
their common part.

## The two outer ranks

Write $A_i$ for the disjoint common loss lists of size
$s$. As in the [central band calculation](Five-Full-Band.md#the-central-band),
$$
   P(X)=U+A_I+L+R+P,\qquad P(Y)=U+N,\qquad |N|=st+2 .
$$
Here $A_S$ denotes the union for $i\in S$, and first
losses at $X,Z$ are $A_i+L,A_i+R$ respectively. At
$x=X-S+T$, $|S|=|T|=p$, the excesses from $X,Y$ are
two and three. Indeed their sum is at least five, and
these are their individual upper bounds. Only names
distinguishing the ends change. Every first change on
the way from either end has occurred, since undoing one
would give excess at least three or four, respectively,
on the remaining distance. Thus the $I$ lists are exact,
$L$ is absent and $R$ present.

Exchanging a retained $I$ point with an omitted one
requires $s$ losses and $s$ gains, so the
[one-sided capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
give $z(x)\in\{0,1\}$. Parity from $X$ gives $z(x)=1$.
The losses and gains from $X$ each have size $sp+1$.
It follows that $P$ is present, and that the gains
are unchanged under the $I$ exchanges by the gain
capacity and equal offsets. This proves the assertions
of independence and size. Applying the same argument at
$Z$ and complementing gives the two readings
$$
 \begin{aligned}
   P(X-S+T)&=U+A_{I-S}+R+P+G(T),\\
   P(Y-T+S)&=U+A_S+R+(N\setminus F(T)).
 \end{aligned}                                                \tag{2}
$$

## A drop isolates both ends

Suppose $Q\in G(T)\cap F(T')$ for disjoint $T,T'$.
Fix any increasing chain of $J$ sets $T_a$ from $T$
to $J-T'$ of sizes $a=p,\ldots,t-p$. Pair each $T_a$
with **all** $a$-sets $S\subset I$ of departures. At
$x=X-S+T_a$ put $e_x=E(X,x)$ and $f_x=E(Y,x)$.
Both distances are below $q$, so $\{e_x,f_x\}=\{2,3\}$
and again only distinguishing names change.

* If $x$ has $Q$, it has all retained $I$ lists and $R$.
  Take $w=Y-T'+S'$ with $S'\subseteq I-S$ of size $p$.
  This is on a shortest path from $Y$ to $x$. For $c$
  changes from $Y$ to $w$ undone at $x$ we have
  $f_x-2+2c=E(w,x)\le3$. One such change is already
  $Q$ by (2), so no other is possible. Vary $S'$.
* If $x$ lacks $Q$, it lacks all departed $I$ lists
  and $L$, by the same argument with $X-S'+T$ for
  $S'\subseteq S$ of size $p$.

Consider any edge $x\to y=x-h+j$ along the chain,
$h\in I-S$, on which $Q$ drops out. The loss of $Q$
undoes a change from $X$. Hence
$$
              2\le e_y\le e_x+1-2\le2 .
$$
Thus the edge is full and $e_x=f_y=3$.
Every first change from $X$ towards $x$ and from $Y$
towards $y$ has occurred, since undoing one would cost
excess at least four over a distance below $q$.

In particular the $I$ lists are all correct at both
vertices. The edge loses $A_h$ and $Q$, so $z(x)\ge1$.
Parity of $e_x$ makes $z(x)$ even, whence $z(x)\ge2$.
Fullness gives $z(y)=1-z(x)\le-1$.

At this fixed rank $a$, every vertex adjacent to $x$
by an exchange within $I$ **lacks** $Q$. Otherwise it
would contain the entire newly retained list, exceeding
the gain capacity $s+1-z(x)\le s-1$. Similarly every
$I$ neighbor of $y$ **has** $Q$, since otherwise $y$
would have to lose an entire departing list against
its loss capacity $s+z(y)\le s-1$.

## Counting paths

Choose a uniformly random order of $I$ and use its
first $a$ entries for $S$ at each rank $a$. The path
starts with $Q$ and ends without it by (2). On the
other hand, at rank $a$ all possible sources of drops
form an independent set in the Johnson graph on
$a$-subsets of $I$. They have disjoint lower shadows,
so their fraction is at most
$$
                   \frac{\binom t{a-1}}{a\binom ta}
                         =\frac1{t-a+1}.
$$
For each such source at most one of the $t-a$ next
departures gives a drop, since the possible destinations
are pairwise adjacent and a drop isolates its destination
among vertices lacking $Q$. Thus the expected number of
drops is at most
$$
       \sum_{a=p}^{t-p-1}\frac1{(t-a+1)(t-a)}
                    =\frac1{p+1}-\frac1{t-p+1}<1 .
$$
This contradiction proves (1).

## Every opposite overlap is determined

Suppose further that
$$
                            m<q .                           \tag{3}
$$
This holds in particular at $q+r=n$, $p=r-1$, since
$m<r$ and [$q\ge3r+1$](Three-Times-Threshold.md#result).
We claim for arbitrary $p$-sets $T,T'$ that
$$
               |G(T)\cap F(T')|=s|T\cap T'| .                  \tag{4}
$$
Write $k=|T\cap T'|$. Replace the $k$ common points in
$T$ by fresh points outside $T\cup T'$ to make it disjoint
from $T'$. On each exchange $G$ loses at most $s$ names,
by (2) at fixed $S$ and the equal offsets. Thus (1)
gives the upper bound $sk$.

For the diagonal, take the same $p$-set $S$ of $I$ on
both sides. At $x=X-S+T$, $y=Y-T+S$ the distance is
$t$. In (2) the $I$ lists contribute $st$ differences
and $P$ contributes one. Inside $N$ there are
$st+2-2(sp+1)+2|G(T)\cap F(T)|$ differences. Hence
$$
            E(x,y)=1+2\big(|G(T)\cap F(T)|-sp\big).
$$
Since $d(x,y^c)=m<q$ we have $E(x,y)\ge0$.
Integrality gives (4) on the diagonal.

For all $T,T'$ the same exchange bound within $G$ gives
$|G(T)\cap G(T')|\ge sp+1-s(p-k)=sk+1$. Passing from
$G(T')$ to $F(T')$ loses just one name by the diagonal
case. This proves (4) in full.

Identify sets with their incidence vectors. For neighboring
$T,T'$ the two vectors
$$
             G(T)-G(T'),\qquad F(T)-F(T')
$$
have squared norms at most $2s$ by equal offsets and
exchange capacity. Their inner product is exactly $2s$
by (4). Hence they are equal.
By connectivity $G(T)-F(T)$ is constant, and by (4) on the diagonal it is the
difference of two distinct unit vectors $Q-W$.

Set $H(T)=G(T)-Q=F(T)-W$.

## Common realization on the outer ranks

There is a partition of $N$ into disjoint $s$-sets
$N_j$ for $j\in J$ and two single names $Q,W$ such that
$$
                 G(T)=N_T+Q,\qquad F(T)=N_T+W                 \tag{5}
$$
for every $T$, where $N_T$ denotes the union of the $N_j$.

The Gram matrix of $H$ is precisely
$s$ times that of the incidence vectors of $T$, by (4).
Consequently each coordinate of $H$ is a linear form
$\sum_{j\in T}a_j$ on the slice. Indeed any linear
dependence among the incidence vectors has squared norm
zero under the replacement by $H$ as well.

Every such form takes values in $\{0,1\}$. Comparing two
sets differing in one place gives $a_j-a_l\in\{-1,0,1\}$.
If each of two distinct coefficient values occurred at
least twice, replacing two low points by two high ones
would change the form by two. This is possible to test
since $2\le p\le t-2$. Thus each nonconstant coordinate
records membership or nonmembership of one point.
Two disjoint $p$-sets can both avoid any prescribed point,
ruling out nonmembership and constant one by (4).
Taking two sets with intersection exactly $\{j\}$ shows
that precisely $s$ coordinates record $j$. This accounts
for all $st$ positions apart from $Q,W$, proving (5).

In particular the first gain list at $X$ on inserting $j$
is contained in $N_j+Q$, by intersecting (5) over $T$
containing $j$ and using the exact first changes. At $Z$
it lies in $N_j+W$. Thus a short common gain column can
now differ from its full list only by exchanging one
member for the corresponding extra name at one or both
starts. If both exchange, they exchange out the same
member whenever $m<q$, by the
[one-unit shortage bound](First-Five-Units.md#a-zero-on-the-exterior).
