# What an actual shortest interval can change

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Strict localization](Strict-Half.md) ·
[Tight endpoint palettes](Two-Spare-Paths.md#repeated-names-at-both-ends)

## Separation by the departing and arriving points

Let $n=k+1$ and suppose a saving at demand $1+e(C)$ on
$KG(2k+2,k)$ uses $W+3$ names, where $W=\sum e_i$.
Raise each weight to $s=\max e_i$ by adding stars.
Use a [monotone complementary extension](Cut-Paths.md#an-integer-inequality-on-every-path)
of all $2sn+3$ names and write $P$ for its palettes. On the
$n$-sets put $z(X)=|P(X)|-sn-1$, so $z(X^c)=1-z(X)$.

For a neighbor $Z=X-i+j$ the palette can lose at most
$s+z(X)$ names and gain at most $s+1-z(X)$, by containment
between $P(X-i)$ and $P(X+j)$. In particular the distance
is at most $2s+1$. On an edge of length $2s+1$ the losses
are **exactly** $P(X)\setminus P(X-i)$ and the gains are
$P(X+j)\setminus P(X)$. These complete lists depend only
on the departing and arriving points respectively.

Take a [shortest pair](First-Excess.md#the-interval-has-no-other-changing-labels)
$X,Y$ at Hamming distance $2sr+3$ for Johnson distance $r$,
minimizing $r$ with excess at least three. Thus
$3\le r<n/2$. Write $I=X\setminus Y$, $J=Y\setminus X$,
$t=n-r$, $x=z(X)$ and $y=z(Y)$. The sets of changes
$S_{ij}$ at $X-i+j$ from $X$ and $T_{ij}$ at $Y-j+i$ from
$Y$ have size $2s+1$, with all names in
$U=P(X)\mathbin{\triangle}P(Y)$. Thus
$$
             S_{ij}=D_i\sqcup G_j,\qquad
             T_{ij}=H_i\sqcup E_j ,
$$
where $D_i,H_i$ are losses at $X$ and gains at $Y$ respectively,
and $G_j,E_j$ are gains at $X$ and losses at $Y$. In particular
$D_i,H_i$ lie on the $P(X)\setminus P(Y)$ side, $G_j,E_j$ on
the opposite side. Their sizes are
$$
          s+x,\quad s+1-y,\quad s+1-x,\quad s+y
$$
in the order $D_i,H_i,G_j,E_j$. Note that $x+y$ is odd by the
odd distance of the endpoints.

## An additive array of exterior distances

The common lists
$$
        A_i=D_i\cap H_i,\qquad B_j=G_j\cap E_j
$$
are pairwise disjoint. Indeed $D_i\cap H_l=\varnothing$
for $i\ne l$, and $G_j\cap E_h=\varnothing$ for $j\ne h$,
by the [off-row and off-column test](First-Excess.md#the-first-and-last-exchanges).
Each list has size at most $s$. For instance $A_i$ is contained
in $D_i\setminus D_l$ for $l\ne i$. Comparing $X-i+j$ with
$X-l+j$, the two $D$-lists have the same size and symmetric
difference at most $2s+1$. Use the same argument for $B_j$.

Set $u_i=s-|A_i|$, $v_j=s-|B_j|$. The exterior pair
$X-i+j,(Y-j+i)^c$ has distance $t$ and Hamming distance
$$
                        2st+2+2u_i+2v_j .                       \tag{1}
$$
Indeed $a_{ij}=|S_{ij}\setminus T_{ij}|=1+u_i+v_j$.
Consequently
$$
          \max_i u_i+\max_j v_j
                    \le\left\lceil t/(r-1)\right\rceil-1 .
$$
Split a geodesic into pieces of length at most $r-1$,
each of excess at most two. In particular if $t\le2r-2$,
one entire set of lists has size $s$ throughout, and
the other has sizes $s$ or $s-1$. Every short list gives
an **entire row or column** of exterior intervals of
excess four.

The two sides of $U$ separately have sizes
$sr+(3+x-y)/2$ and $sr+(3-x+y)/2$, by taking the sum
and difference. This also bounds the pools outside the
common lists. For example the names of $D_i\setminus A_i$
and $H_i\setminus A_i$ come from disjoint pools with
combined size at most $\sum_i u_i+(3+x-y)/2$.

## One full list centers both endpoints

Let $b$ be the smallest of all $u_i,v_j$. Then
$$
                         -b\le x,y\le1+b .
$$
For example suppose $u_i=b$ and compare $X-i+j,X-l+j$
with $l\ne i$. The directional changes are equal in size
and at least $s-b$, since $D_i\setminus D_l$ contains $A_i$.
Both vertices have offset $1-x$ by saturation from $X$.
Their loss and gain capacities give the bound on $x$.
Use the $H$-lists for $y$, or compare two columns when a
$v_j$ is smallest.

In particular **any one full list**, as always occurs when
$t\le2r-2$, allows us to orient the two endpoints so that
$x=1,y=0$, by oddness of $x+y$. In this orientation every
$D_i,H_i$ has size $s+1$ and every $G_j,E_j$ size $s$.

## Rigidity on all proper intermediates

Suppose $u_i=v_j=0$ throughout and use this orientation.
Then $G_j=E_j=B_j$, and $D_i=A_i+L$, $H_i=A_i+R$ with
$L,R$ distinct names independent of $i$. Indeed the pool
on the first side has only two places left, and each
kind of list needs one, disjointly. Let $M$ be the last
name on the other side.

For every proper intermediate $Z$ on a shortest path
from $X$ to $Y$ the following statements hold.

* The names outside $U$ retain their common endpoint values.
  The names $L,R$ are respectively absent and present, and
  $z(Z)\in\{0,1\}$.
* All $s$ names of each $A_i$ have value $[i\in Z]$.
* Among all $B_j$ at most one name differs from $[j\in Z]$.
  A surplus name requires $M$ absent and $z(Z)=1$.
  A missing name requires $M$ present and $z(Z)=0$.
  With no error, $M$ has value $z(Z)$.

These are values of the actual palettes, before complementing
any individual label.

### At most one wrong name

Put $p=d(X,Z)$ and let $F=P(X)\triangle P(Z)$. Append a
change bit $h$ if $|F|$ is odd to make the augmented set
$F'$. By the [shortest interval calculation](First-Excess.md#the-interval-has-no-other-changing-labels)
$F'\subseteq U\cup\{h\}$ and $|F'|=2sp+2$. Write
$$
 O=\bigcup_{i\notin Z,\ i\in I}A_i\ \cup\
   \bigcup_{j\in Z,\ j\in J}B_j,\qquad |O|=2sp.
$$

For $i\notin Z,j\in Z$ compare with $X-i+j$, at distance
$p-1$. Its augmented change set $A_i\cup B_j\cup\{L,h\}$
has size $2s+2$. The augmented distance is at most
$2s(p-1)+2$, so at most one member of this set is outside
$F'$. Symmetrically for $i\in Z,j\notin Z$ comparison
with $Y-j+i$ shows that at most one member of
$A_i\cup B_j\cup\{R,h\}$ lies in $F'$.

If $h$ is absent from $F'$, then $F$ contains $O+L$ plus
exactly one further name. If $h$ is present then $F$ is a
subset of $O\cup\{L,M\}$ omitting exactly one name. Since
$L,R$ are initially present and $M$ initially absent, these
options give the asserted patterns except for the following
two possibilities at offset $-1$ and their reversals at
offset $2$.

* Both $L,R$ have been lost with $M$ absent, all lists correct.
* Just $L$ of the three names has changed, and one $A_i$
  has an erroneous absence.

The reversals are obtained by taking the interval from $Y^c$
to $X^c$, the intermediate $Z^c$ and interchanging $L,R$.
This keeps $I,J$ and their lists and sends $z$ to $1-z$.

### Two possible arrivals suffice

Suppose $z(Z)=-1$. Neither $p=1$ nor $p=r-1$ is possible
by the first and last exchange formulas. Thus at least two
members of $I$ remain in $Z$, so choose $i\in I\cap Z$
whose $A_i$ is correct. Choose distinct $b,c$ in
$(I\cup J)\setminus Z$. Both $Z-i+b$ and $Z-i+c$ are
proper intermediates.

The loss capacity $s-1$ at $Z$ forces at least one member
of $A_i$ to remain present at each new vertex. This is an
erroneous presence there. The preliminary list of possibilities
puts both vertices at offset $2$ with **every other list
correct**. But the exchange from $Z-i+b$ to $Z-i+c$ gains
all $s$ names of the list for $c$ and has gain capacity only
$s-1$. This contradiction and reversal prove rigidity.

## A tree on each fixed arriving set

Fix $\varnothing\ne Q\subsetneq J$ and vary the choices from
$I$ while $Z\cap J=Q$. The readings on the $B$-lists and
$M$ lie on a tree. In set notation put $B_Q=\bigcup_{j\in Q}B_j$.
The two central vertices are $B_Q$ and $B_Q+M$. At the first
one may add a single member of an outside list, at the second
one may delete a single member of $B_Q$. These are all leaves
in the induced Hamming graph. Steps within the slice traverse
edges or stay, since the $A$-lists spend $2s$ changes.

The rigid case therefore leaves a specific problem of comparing
these trees for neighboring $Q$, while the alternative in (1)
gives whole families of longer intervals to compare. Neither
argument requires the palettes at proper intermediates to be
minimal coverings on their facets.
