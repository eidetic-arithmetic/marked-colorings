# Orienting the four-unit interval to absorb an error

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The first product coloring](Four-Product-Colors.md) ·
[The long interval](Three-Neighbor-Colors.md) ·
[Endpoint arrays](Opposite-Slices.md#endpoint-lists-at-four-units)

## One third of the diameter up to a constant

Take any monotone complementary extension of a saving with $W+3$
colors at demand $1+e(C)$ on $KG(2n,n-1)$, with nonnegative
integral point weights of total mass $W$. As in
[the two thresholds](Opposite-Slices.md#two-distances), write
$r,q$ for the first distances of excess at least three and
at least four over the total weight of points changing membership.
Then
$$
                          n\ge3r-10.                            \tag{1}
$$
More precisely if $q\le2r-2$
write $m=n-q$, so $m>r$ by the same reference. For $m\le2r-2$
the following conditions on positive integers $p,e$ are impossible.
$$
 \begin{gathered}
    2p+4\le q,\qquad q-p+e<r,\qquad n-2p-2e<r,\\
    e\le p,\qquad q-2(p-e)\le m .
 \end{gathered}                                                 \tag{2}
$$
This removes the condition $m-e<r$ from the
[second set of exchanges](Four-Product-Colors.md#a-second-set-of-exchanges)
at the cost of one more color.

## Choosing the direction of travel

Equalize to $s$ by adding stars. Take a first four-unit pair
$X=IK,Y=JK$, with $I,J$ of size $q$, $K,V$ of size $m$,
and use the [four exceptional names](Four-Product-Colors.md#the-four-exceptional-names).
Write $A_i,B_j$ for the **recovered** lists of size $s$
at $i\in I,j\in J$. On the middle choices $CK$ they read
membership, and the other names have fixed readings.
Off the lists $X$ differs from these readings on $U_0$ and
$Y$ on $U_1$, two disjoint pairs. Both endpoints have offset
zero.

We may order $X,Y$ so that the full steps $X-i+j$ and
$Y-j+i$ have respective change sets
$$
          S_{ij}\supseteq B_j\cup\{L\},\qquad
          T_{ij}\supseteq A_i\cup B_j                         \tag{3}
$$
for a fixed $L\in U_0$. Indeed in the
[endpoint arrays](Opposite-Slices.md#endpoint-lists-at-four-units)
one entire side of the **common** lists has size $s$, since
$u_i+v_j\le1$ for all $i,j$. Take this to be the column side,
interchanging endpoints if necessary. In the
[recovery](Opposite-Slices.md#recovery-of-every-point-list)
the first gains are $G_j=B_j\cup\{L\}$ and the reverse gains
are $H_i=A_i\cup\{R\}$. Since $L$ belongs to every $G_j$ it
cannot occur in any reverse loss list, by disjointness for
different rows and columns. Thus the common column lists are
precisely $B_j$, proving (3).

## How much one error costs

Take $Z=C\beta$ as in the first product coloring, with $C$
at rank $p$ and $\beta$ at distance $e$ from $K$ in $K\cup V$.
The rank is allowed since $p,q-p<r$. Write
$$
       x=E(X,Z),\quad y=E(Y,Z),\quad t=E(CK,Z),
       \qquad F=P(X)\triangle P(Z).
$$
All three excesses are at most two. Write $u$ for the number
of wrong list entries at $Z$ on points that change membership
from $X$ to $CK$, and $v$ for the number on the remaining
internal points. Every wrong list entry costs twice on the
path $CK,Z,CV$. Every other name separates $CK,CV$.
Consequently
$$
            3-t+2(u+v)=E(Z,CV)\le4,
$$
where the upper bound follows by splitting $m-e\le2r-2$.
Thus $u+v\le1$.

Put $\alpha=|F\cap U_0|,\ \gamma=|F\cap U_1|$. Counting
the cancellations on $X,CK,Z$ and $Y,CK,Z$ gives
$$
             x=t-2+2\alpha-2u,\qquad y=t+2-2\gamma-2v .        \tag{4}
$$
If $x=1$ then $\alpha\ge1$. If $x=2$ then $L\in F$.
Indeed take any $i\in I\setminus C,j\in J\cap C$. At
distance $p+e-1$ the excess from $X-i+j$ is
$x-1+2|S_{ij}\setminus F|\le2$, giving the assertion by (3).

**If $x=2$, the set $F$ contains a second name of
$U_0\cup U_1$.** Otherwise $\alpha=1,\gamma=0$.
Equation (4) gives $t=2,u=0$, then $v=1,y=2$.
For every $i\in I\cap C,j\in J\setminus C$ compare from
$Y-j+i$ at distance $q-p+e-1$. This gives
$$
        y-1+2|T_{ij}\setminus(P(Y)\triangle P(Z))|\le2.
$$
Hence every entry of $A_i,B_j$ changes from $Y$ by (3).
These are all the lists counted by $v$, and they are
therefore correct, a contradiction.

## Five colors

Color each choice using one of the two singletons in $U_0$
or one of the three pairs containing $L$ in $U_0\cup U_1$.

* For $x=2$ choose a pair contained in $F$.
* For $x=1$ choose a singleton in $F\cap U_0$. Do the same for
  $x=0$ with $\alpha\ge1$. For $x<0$ use either singleton.
* For $x=0,\alpha=0$ we have $t=2,u=0$. Necessarily
  $\gamma\ge1$, since otherwise $v=1,y=2$, excluded by
  exactly the same reverse-step test as above. Choose
  the pair of $L$ and any name in $F\cap U_1$.

For any two choices disjoint on removals and additions in
all four blocks, with ranks $p,e$ and $p',e'$ satisfying
$n-p-e-p'-e'<r$, we have
$$
          1\le E(Z,Z')=x+x'-2|F\cap F'|
$$
by complementation. Equal singleton colors give a nonpositive
right side. Equal pair colors do too, since if one end has
$x=0$ and the other has $x'=2$, the second name is shared.

As in the [first product coloring](Four-Product-Colors.md#a-second-set-of-exchanges),
match both pairs of pools and descend $p-e$ times on the
second pair. This gives a five-coloring of $KG(q,p)$ where
at least six colors are needed, proving (2).

## Substitution

The [long case](Three-Neighbor-Colors.md#one-more-unit)
gives $n\ge3r-2$ for $q\ge2r-1$. In the other case suppose
$n\le3r-11$. Then $r+1\le q\le2r-12$ since $m>r$.
In particular $m\le2r-2$. Put $a=q-r+1$.

Adjoin one dummy index to $[q]$ if $q$ is odd, writing $Q$
for the resulting even size. For every subset of size
$(Q-4)/2$ retain only its $p$ real indices. Make these
matched exchanges on the first pair of pools and apply
[two-point descent](Odd-Split.md#a-random-embedding) $a$
times on the real indices to obtain $e=p-a$ matched exchanges
on the second pair. The same rule preserves disjointness
even between different ranks. It is applicable since
$$
 p\ge(q-5)/2>a,\qquad q-2a=2r-2-q<m .
$$
We have $q-p+e=r-1$ and $p\le q/2$. Disjoint subsets give
$p+p'\ge Q-4-(Q-q)=q-4$ and hence
$$
          p+e+p'+e'=2(p+p'-a)\ge 2r-10>n-r .
$$
The five colors would therefore color $KG(Q,(Q-4)/2)$,
whose chromatic number is six. This proves (1).
