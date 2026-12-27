# A shortened loss row is impossible at excess five

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Two repetitions](Three-Repeated-Names.md#closer-to-the-end-there-are-at-most-two) ·
[Central band](Five-Full-Band.md#result)

## Result

In a minimizing extension with $q+r=n$, orient any shortest
five-unit interval from $X=IK$ to $Y=JK$ with $X$ and $Z=Y^c=IV$
high as in the [endpoint arrays](First-Five-Units.md#a-zero-on-the-exterior).
Then **every common loss row of $X,Z$ is full**. In
particular there must be a short gain column by the
[central band theorem](Five-Full-Band.md#result).

Suppose there is a short row. We first reduce to a single
short row and give the exact readings on two opposite bands. Write $m=n-t$ and $p=r-1$. Here
$3\le m<r$ by the [last-distance theorem](Last-Five-Bound.md#theorem)
and $t>q\ge 3r+1$ by the [threshold bound](Three-Times-Threshold.md#result).
In particular $t\ge3p$.

## The extra gain on an outer rank

Let $A_i$ be the common loss lists and $B_j$ the common
gains, the latter all full since a row is short. Let $a$
be the number of short rows. By [two repetitions](Three-Repeated-Names.md#closer-to-the-end-there-are-at-most-two)
we have
$$
                 D_i=A_i+L,\qquad H_i=A_i+R
$$
as the loss lists at $X,Z$ on full rows, and
$$
           D_i=A_i+L+\lambda_i,\qquad H_i=A_i+R+\rho_i
$$
on short rows. Here $L,R$ are different, the $\lambda$ and
$\rho$ families are disjoint from each other and from $L,R$.
There is at most one repeated value among the $\lambda_i$
and similarly among the $\rho_i$. These names together
with $L,R$ fit into the $a+3$ positions outside the common
lists in $P(X)\setminus P(Y)$. There are two remaining
positions $Q,W$ in $P(Y)\setminus P(X)$ outside the $B_j$.

Take $x=X-S+T$ for $S\subset I$, $T\subset J$ with
$|S|=|T|=p$. By the same two-repetition result
$E(X,x)=2$ and $E(Y,x)=3$, and all first-step
predictions are exact. In particular all $B_j$ are
correct, every loss in $D_i$ for $i\in S$ has occurred
and every name of $H_i$ for $i\notin S$ is present.

Exchanging within $J$ spends at least $s$ gains and
$s$ losses, so $z(x)\in\{0,1\}$. Even excess from $X$
gives $z(x)=1$. Hence $x$ has lost $sp+1$ names and
gained $sp+1$ names from $X$. The gains are exactly
the $B_j$ for $j\in T$ and **one of $Q,W$**, since
only distinguishing names can have changed. At fixed
$S$ varying $T$ cannot change this extra gain, by the
same exchange bound and equal offsets.

## Three disjoint choices and a single full row

Suppose a secondary loss name $\lambda$ occurs in at
least three rows. Choose three pairwise disjoint $p$-sets
$S$ each hitting one occurrence. Use also pairwise
disjoint arrivals $T$. Two of these three choices gain
the same extra name. Both also lose $L,\lambda$. Thus
their palette distance is at most
$$
                      2(2sp+2)-6=4sp-2 .
$$
Their Johnson distance is $2p>m$, contradicting minimality
of $t$ after complementation. Repeat with $Z$ to bound
the multiplicities of $\rho$ in the same way.

This gives at least $a-1$ distinct $\lambda$ and $a-1$
distinct $\rho$, so $2(a-1)\le a+1$. Thus $a\le3$,
and some row $h$ is full. An exchange of $h$ with any
other $I$ point must change the entire $A_h$. At equal
offsets one can gain and lose at most $s$ names each,
so the extra gain among $Q,W$ cannot switch on that
exchange. The exchanges of $h$ alone connect the rank
of $p$-subsets, since transpositions with $h$ generate
all permutations. The extra gain is therefore constant.

If a secondary loss name repeats even twice, use two
disjoint choices as above to get the same contradiction.
At $Z$ the same full row makes the extra gain constant
there too, ruling out a repeated $\rho$.
Thus $2a\le a+1$, proving $a=1$ under our assumption.

## Exact readings on both sides

Let $i_0$ be the sole short row and put
$\lambda=\lambda_{i_0},\rho=\rho_{i_0}$. Write
$U=P(X)\cap P(Y)$ and index an intermediate by its
$t$-set $x$ on $I\cup J$, suppressing $K$. Set
$$
               C(x)=U+\sum_{i\in I\cap x} A_i+
                          \sum_{j\in J\cap x} B_j .
$$
Then after naming the extra gain at rank $p$ by $Q$ we have
$$
\begin{array}{c|l}
 |J\cap x| & P(x)\setminus C(x) \\ \hline
 r-m+1,\ldots,r-1 & R+\rho+Q+ [i_0\in x]\lambda\\
 t-r+1,\ldots,t-r+m-1 & R+W+[i_0\in x]\rho .
\end{array}
$$
Here $C(x)\subset P(x)$ on both bands. Indeed on any
lower rank in the display the preceding exact-prediction
and offset argument applies. The union of the required
losses already has size $s|J\cap x|+1$, giving the
first form. The extra gain is constant across these ranks
too, since one can move between consecutive ranks by
exchanging a full $I$ row with a $J$ point.

Apply this also at $Z$ and complement to obtain the
upper form with an extra letter of $Q,W$. It must be $W$.
Otherwise take opposite $x,-x$ at these ranks with
$i_0\notin x$ on the lower rank. The displayed parts
then agree and the common lists contribute only $2st-1$
changes, contrary to $E(x,-x)\ge1$ since $m<r$.

## The extra name cannot be lost

Increase rank from $p$ to $t-p$ by removing $I$ points
other than $i_0$ and inserting $J$ points. This is possible,
for instance keeping $i_0$ throughout. On some step
$$
                              y=x-h+j
$$
the name $Q$ is lost, by the two exact readings above.
Both distances to the ends of the interval are below $q$
throughout this path, so the two excesses from the ends
are two and three in some order.

Choose a rank $t-p$ vertex $T$ on a shortest path from
$Y$ to $x$, using among its $p$ exchanges the removal
of $j$ and insertion of $h$. It contains all $A_h$ and
omits all $B_j$. At most one change from $Y$ to $T$
is undone at $x$, since with $c$ such changes
$$
                    E(T,x)=E(Y,x)-2+2c\le3 .
$$
That change is already $Q$, absent at $T$ and present
at both $Y$ and $x$. Thus $x$ contains $A_h$ and omits
$B_j$. Use the rank $p$ in the same way from $X$ to
$y$, with $h$ removed and $j$ inserted. The gain of $Q$
on that rank is undone at $y$, so $y$ omits $A_h$ and
contains $B_j$.

Consequently $x\to y$ is full with $s+1$ losses and
$s$ gains, since both point lists have size $s$ and
$Q$ is lost too. Hence $z(x)=1$. But the loss of $Q$
undoes a change on the path from $X$ through $x$, so
$$
                  2\le E(X,y)\le E(X,x)+1-2 .
$$
This requires $E(X,x)=3$, impossible for two vertices
of the same offset. This proves the result.
