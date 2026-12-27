# Fixing all changed names after a two-exchange deficit

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[First intervals](First-Excess.md) · [Odd boundary](One-Bit-Slice.md) · [Tree collision](Four-Residual.md#why-disjointness-is-impossible)

## Hypotheses and conclusions

Use $2sn+3$ binary labels on the $n$-sets of $2n$ points,
opposite at complements with distance $D$ at most $2s+1$
on edges. Write $E=D-2sd$ for Johnson distance $d$, and $r$
for the least distance at which $E\ge3$. Assume
$$
         n\le2r+1,\qquad E\ge0\quad\text{for }d\ge3.         \tag{1}
$$
These hold on the [odd boundary](One-Bit-Slice.md#the-exact-slice)
of the marked problem. Then the following hold.

1. At $d=2$ every negative excess equals $-1$. On such a pair
   every changed name is **independent of all common choices**:
   fixing the two points chosen on either side and excluding
   the two chosen on the other side fixes its reading there.
2. Every edge has $E\ge-1$.

In particular the [defect configurations](Defect-Fans.md#the-alternatives)
are necessary for a marked saving on this boundary.

## Fixing the readings

The lower bound at distance two follows by extending one
step to distance three. Suppose $X,Y$ have distance two and
excess $-1$. Fix their four differing points and make the
same $p$ exchanges on the remaining points on both sides,
obtaining $X',Y'$. For $1\le p<r$ these comparisons give
$$
       D(X',X)\le2sp+2,\qquad D(X',Y)\ge 2s(p+2).
$$
A name changed on both $X'X$ and $XY$ would subtract two
from the sum of the first distance and $4s-1$, impossible.
Thus $X'$ retains the $X$ readings on the difference set,
and likewise $Y'$ retains the $Y$ readings. The same holds
when $n-2-p<r$ by taking complements. These cases cover
all choices since $n-2\le2r-1$.

## Excluding a larger edge deficit

Every edge has $E\ge-2$ by extending twice. Suppose an edge
has $E=-2$. Write its ends as $X=A+i,Y=A+j$, where $A$
has size $t=n-1$, and let $B$ be the $t$ points outside
$X\cup Y$. Let $U$ be the set of $2s-2$ changed names.
For each exterior exchange $\alpha=(a,b)\in A\times B$,
let $S_\alpha,T_\alpha$ be the sets changed in making this
exchange from $X,Y$, respectively. Denote the new vertices
by $X_\alpha,Y_\alpha$.

Each such step is full and avoids $U$ since $X_\alpha,Y$
and $X,Y_\alpha$ have distance two. Both these pairs have
excess $-1$. Moreover $S_{ab}\cap T_{cd}=\varnothing$ for
$a\ne c,b\ne d$, by applying (1) at distance three to
$X_{ab},Y_{cd}$. On the other hand
$$
             |S_{ab}\triangle T_{ab}|\le3
$$
by comparing adjacent $X_{ab},Y_{ab}$. These sets have
equal size $2s+1$, so their intersection has size at least
$2s$.

The [same cell argument](First-Excess.md#the-first-and-last-exchanges)
and [row and column rigidity](First-Excess.md#rigidity-when-all-cells-have-difference-one)
apply here. Indeed two $S$-sets or two $T$-sets in one row
or one column meet in at least $s+1$ by adjacency. Thus
$S_{ab}=T_{ab}$ is impossible: it would meet $S_{ad}$
and $T_{cb}$ in at least $s+1$ each despite their disjointness.
Consequently there are disjoint lists $D_p$ of size $s$ for
all $p\in A\cup B$ and two distinct further names $L,R$
such that
$$
     S_{ab}=D_a\cup D_b\cup\{L\},\qquad
     T_{ab}=D_a\cup D_b\cup\{R\}.
$$
All are outside $U$. There are exactly three names remaining.

For any $t$-set $C\subset A\cup B$, write $X_C=C+i$,
$Y_C=C+j$, using $C$ as a set rather than an exchange.
Call $C$ proper if $C\ne A,B$. On proper $C$ the readings
at $X_C$ have the following form.

* The names in $U$ agree with $X$, while $L$ is reversed
  from $X$ and $R$ unchanged.
* All $D_p$ are the signed membership indicators of $p$
  with signs chosen to agree at $X$.

Indeed apply the first part to $X_{ab},Y$ whenever $a\notin C$,
$b\in C$. This gives the changed $D_a,D_b$ and $L$ readings
and retains the $X$ values on $U$. Apply it to $X,Y_{ab}$
whenever $a\in C,b\notin C$ to obtain the unchanged
$D_a,D_b$ and $R$ readings. Properness permits all these
tests. On $Y_C$ the same description holds with $X,Y$ and
$L,R$ interchanged.

## Three remaining names

Write $H(C)$ for the remaining three readings on $X_C$.
For proper adjacent choices the $D_p$ already spend $2s$
changes so $H$ takes a single step or stays. At proper $C$
the difference between $X_C$ and $Y_C$ on $U,L,R$ is
$2s$. Thus the remaining readings differ in at most one bit.
Since the latter at $Y_C$ are the complements of those at
$X_{\bar C}$, we have
$$
                       D(H(C),H(\bar C))\ge2 .
$$
These claims extend to $C=A,B$. The first exchanges from
$X$ do not touch the three readings, nor do those from $Y$.
Thus $H$ is constant across steps incident to $A,B$, and
its readings at $A,B$ are complementary.

This is impossible by the
[tree and deleted-product argument](Four-Residual.md#why-disjointness-is-impossible).
Indeed all triangle paths reduce to a point since the target
graph is bipartite and the steps are single edges or stays.
In the tree lift every triangle therefore spans a vertex or
edge, disjoint from the corresponding span of the opposite
triangle. A common lifted vertex would give equal readings
at one vertex and the opposite of an adjacent vertex,
contradicting the separation of two. The argument applies
since $t\ge2$. This proves the second conclusion.
