# The shortest interval with three units of excess

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Marked reduction](Beyond-Square-Root.md#the-price-consequence) · [Pair flags](Pair-Flags.md)

## A witness within half the diameter plus one

Let $f$ be $2sn+3$ binary labels on the $n$-sets of $2n$ points,
opposite at complements, at Hamming distance at most $2s+1$
on exchanges. Here $s\ge0$ is integral. For a longer list one
can just retain this many labels. Write $d$ for Johnson distance
and $D$ for Hamming distance of the readings. Then some pair at
distance
$$
              3\le r\le \lfloor n/2\rfloor+1
$$
satisfies $D\ge2sr+3$. We prove this for the **least** such $r$
over the whole layer. It exists by oppositeness.

We first give local conclusions without restricting $r$ by $n$.
Let $X,Y$ attain this minimum. Flip individual readings to make
$f(X)$ all zero and identify each reading with its set of ones.
Write $U=f(Y)$.

## The interval has no other changing labels

Take any proper intermediate $Z$, with $d(X,Z)=p$ and
$d(Y,Z)=r-p$. On both shorter intervals the excess $D-2sd$
is at most two. At $p=1$ the first excess is at most one,
so $|U|=2sr+3$. For general $p$ the sum of the two excesses
is three plus twice the number of labels of $f(Z)$ outside $U$.
Consequently
$$
       f(Z)\subseteq U,\qquad |f(Z)|=2sp+1\text{ or }2sp+2.   \tag{1}
$$
Add one parity bit $h=|f|\bmod2$ to obtain $f'$ of Hamming
distance $D'$. This bit is opposite at complements. Write
$U'=U\cup\{h\}$. On a proper intermediate
$|f'(Z)|=2sp+2$ and $f'(Z)\subseteq U'$.

## The first and last exchanges

Put $I=X\setminus Y$, $J=Y\setminus X$. For $i\in I,j\in J$
let
$$
       S_{ij}=f(X-i+j),\qquad T_{ij}=U\setminus f(Y-j+i).
$$
These are subsets of $U$ of size $b=2s+1$ by the endpoint case
of (1). The following hold.

* Two $S$-sets in the same row or column meet in at least $s+1$
  labels, since their vertices are neighbors. The same holds for $T$.
* $S_{ij}\cap T_{kl}=\varnothing$ if $i\ne k$ and $j\ne l$.
  Indeed the corresponding vertices have distance $r-2$, and
  their readings have distance
  $2s(r-2)+1+2|S_{ij}\cap T_{kl}|$.
* $a_{ij}=|S_{ij}\setminus T_{ij}|$ is positive. Otherwise a
  common set of size $2s+1$ would meet $S_{il}$ and $T_{kj}$
  in at least $s+1$ each for $l\ne j,k\ne i$, impossible since
  these two sets are disjoint.

For each cell the two vertices $X-i+j,Y-j+i$ are at distance
$r$ with excess $3-2a_{ij}$. Thus $X-i+j$ and the full complement
of $Y-j+i$ have distance $t=n-r$ and excess **$2a_{ij}$**.
In particular if $t<r$ every $a_{ij}=1$.

## Rigidity when all cells have difference one

Suppose every $a_{ij}=1$. Write $C_{ij}=S_{ij}\cap T_{ij}$
of size $2s$. The sets $S_{il},T_{kj}$ used above each meet
$C_{ij}$ in at least $s$, hence in exactly $s$ by disjointness.
Thus the one element of $S_{ij}\setminus C_{ij}$ belongs to
all the $S$-sets of its row, and by symmetry all of its column.
It belongs to no $T$-set. Indeed it misses $T_{ij}$ by definition,
and for any other cell there is a cell in this cross off both
that cell's row and its column. By connectedness all cells have
the same exceptional element $L$ on the $S$ side. The same holds
for an element $R$ on the $T$ side, different from $L$.

The $C$-sets in a row or column therefore intersect in exactly
$s$ elements. At any cell the intersections with any one row
neighbor and any one column neighbor partition its $2s$ elements,
since those neighbors are disjoint. Keeping one neighbor fixed
shows independence of the other choice. Thus there are disjoint
sets $A_i,B_j$ of size $s$ with
$$
             S_{ij}=A_i\cup B_j\cup\{L\},\qquad
             T_{ij}=A_i\cup B_j\cup\{R\}.
$$
Here disjointness between different rows or different columns
also follows by using two cells off both row and column. There
is a single remaining element $M$ of $U$.

## Moving the interval to the middle

Suppose $r-t\ge3$, so this rigidity holds. On the entire layer
oppositeness and minimality give
$$
 \begin{array}{ll}
    D'\le 2sd+2 & (d<r),\\
    D'\ge 2sd+2 & (d>t).
 \end{array}                                                     \tag{2}
$$
Indeed $D'$ rounds $D$ up to an even integer and the augmented
list has length $2sn+4$.

Consider a vertex $Z$ at distances strictly between $t$ and $r$
from **both** $X,Y$, containing some but not all points of
each of $I,J$. Let $a=d(X,Z)$. Comparing $Z$ to $X-i+j$ tests
the set $S'_{ij}=A_i\cup B_j\cup\{L,h\}$. If $i\in Z,j\notin Z$
then $d(Z,X-i+j)=a+1>t$. Since $|f'(Z)|=2sa+2$ by (2),
the lower bound in (2) gives $|f'(Z)\cap S'_{ij}|\le1$.
If $i\notin Z,j\in Z$ then the distance is $a-1<r$, so
$|f'(Z)\cap S'_{ij}|\ge2s+1$.

The first inequalities force at most one of $L,h$ present,
the second at least one. Equality now forces all of $A_i$ present
precisely for $i\notin Z$ and all of $B_j$ present precisely for
$j\in Z$, with the other sets absent. Comparing to $Y$ in the
same way shows that exactly one of $R,h$ is present. In particular
the three bits $(L,R,h)$ have only the two possibilities
$(0,0,1),(1,1,0)$.

Fix the choices outside $I\cup J$ by making $q=\lfloor t/2\rfloor$
exchanges there from $X\cap Y$ to the complement of $X\cup Y$.
Inside $I\cup J$ take all $r$-sets made by exchanging
$p=\lfloor r/2\rfloor$ or $\lceil r/2\rceil$ points of $I$
for points of $J$. Their distances $p+q,r-p+q$ are strictly
between $t$ and $r$. Indeed $\lfloor r/2\rfloor+\lfloor t/2\rfloor>t$
and $\lceil r/2\rceil+\lfloor t/2\rfloor<r$ for $r-t\ge3$.
This connected graph contains complementary choices in $I\cup J$.
Within one rank its adjacency is the product of two connected
Johnson graphs, and consecutive ranks are joined by an exchange.

On every edge of this graph the $A,B$ lists already spend $2s$
changes. Thus $L,R$ cannot switch together, so $h$ is constant.
With constant parity the original distance is even, hence at
most $2s$. No label outside the $A,B$ lists can change. The
two complementary choices therefore have distance $2sr$ in
$f'$, contradicting (2). This excludes $r-t\ge3$ and proves
the bound.
