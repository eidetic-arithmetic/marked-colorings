# A three-unit excess strictly before the halfway point

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The shortest interval](First-Excess.md) · [The closed interval argument](Half-Excess.md)

## Strict localization

Let $f$ be a list of $2sn+3$ binary labels on the $n$-sets of
$2n$ points. Assume opposite lists at complements and Hamming
distance at most $2s+1$ on Johnson edges, with $s\ge0$ integral.
The shortest distance $r$ of a pair $X,Y$ satisfying
$$
              D(f(X),f(Y))\ge2sr+3
$$
obeys
$$
                         3\le r<n/2 .
$$
The statement also holds for the minimum in any longer list by
deleting labels first. The [half-diameter theorem](Half-Excess.md)
leaves just $n=2r$, with both parities of $r$ possible. We exclude
that case. The proof will use exterior distances two, so the
interior comparison can afford to fall one short of its diameter.

## A product at the boundary

Use the notation of the [first exchanges](First-Excess.md#the-first-and-last-exchanges).
Complement individual labels to make $f(X)=0$. Write
$I=X\setminus Y$, $J=Y\setminus X$, $K=X\cap Y$ and
$V=(X\cup Y)^c$. All four sets have size $r$.

On every interval of length $r$ the excess is at most three,
by taking a first step followed by a shorter interval.
The exterior intervals at the cells $ij$ have length $r$ and
positive even excess $2a_{ij}$, so every $a_{ij}=1$. Thus
we have the [disjoint lists](First-Excess.md#rigidity-when-all-cells-have-difference-one)
$A_i,B_j$ of length $s$ and three remaining names $L,R,M$
in $U=f(Y)$. As before append $h=|f|\bmod2$ to get $f'$,
write $U'=U\cup\{h\}$, and denote the augmented distance
by $D'$. Minimality and complementation give
$$
       D'\le 2sd+2 \quad(d<r),\qquad
       D'\ge 2sd+2 \quad(d>r).                                 \tag{1}
$$

Put $p=\lfloor r/2\rfloor,\ q=\lceil r/2\rceil$. Consider all
$Z=C\cup\beta$ with $C$ choosing $q$ points in **each** of $I,J$
and $\beta$ choosing $p$ points in **each** of $K,V$.
Both distances to $X,Y$ equal $r$. They stay at this boundary
even when $p\ne q$.

Write $b_X=sr+1-D'(X,Z)/2$ and define $b_Y$ similarly.
The [boundary comparison](Half-Excess.md#keeping-the-boundary-distances)
still applies. Indeed $X-i+j$ has distance $r+1$ from $Z$ if
$i\in Z,j\notin Z$ and distance $r-1$ if $i\notin Z,j\in Z$.
By (1) the intersection of $f'(Z)$ with
$A_i\cup B_j\cup\{L,h\}$ has size at most $1-b_X$ in the
first case and at least $2s+1-b_X$ in the second. Since
both occur and $|A_i\cup B_j|=2s$, this forces the lists
to be exact indicators of $i\notin Z,j\in Z$ respectively,
and $L(Z)+h(Z)=1-b_X$. From $Y$ we get
$R(Z)+h(Z)=1+b_Y$.

Now $|f'(Z)\cap U'|=sr+2-b_X+b_Y$ by the difference of the
two distances. The lists account for $s(p+q)=sr$ entries
even at odd $r$. Consequently
$$
                             M(Z)=h(Z).
$$
At fixed $\beta$ the choices of $C$ form a connected product
of two Johnson graphs. On an edge the lists already use $2s$
changes. A change in the original remaining labels must then
use the only extra change, so must change the parity bit, hence
must be a change of $M$. Write $m_\beta(C)$ for that bit.
The other original labels outside the lists depend only on
$\beta$. Denote their joint reading by $g(\beta)$.

## Equal readings far apart

Fix one internal choice $C_0$ and color each $\beta$ by
$m_\beta(C_0)$. For two exterior choices of the same color
there are internal choices $C,D$ with
$$
           d(C,D)\ge r-1,\qquad m_\beta(C)=m_\gamma(D).         \tag{2}
$$
Indeed any two adjacent internal choices have a common choice
far from both. At even $r$ take the complement of the first
within $I\cup J$. At odd $r$ in the changed half take the
complement of the intersection of the two $q$-sets, meeting
each in one point. In the unchanged half take the complement
plus one point. Both distances are $2(q-1)=r-1$.
If (2) fails, adjacent choices have equal $m_\beta$ by
comparison to this common choice with $m_\gamma$.
Both functions would therefore be constant and opposite,
contradicting their values at $C_0$.

## An exterior rectangle

If same-color $\beta,\gamma$ have distance two, use (2).
The distance between $C\cup\beta,D\cup\gamma$ exceeds $r$.
Removing the $2s\,d(C,D)$ changes in the lists and using
equality of $M,h$, inequality (1) gives
$$
                      D(g(\beta),g(\gamma))\ge4s+2 .
$$
In particular the same bound holds in the original labels
with the common interior $C_0$.

In each exterior half, choose three mutually adjacent
$p$-sets by fixing $p-1$ elements and varying one. This is
possible since $r-p+1\ge3$. Their product gives a binary
$3\times3$ array. Some $2\times2$ rectangle has equal colors
on each diagonal. Indeed incomparable row supports give a
checkerboard. For nested supports, repeated rows suffice by
taking two positions of the same color. For three strictly
nested rows the middle one has two zeros or two ones, shared
with the smaller or larger row respectively.

At fixed $C_0$ this rectangle is a square of two independent
exchanges. Both diagonals have distance at least $4s+2$,
contradicting the [common Johnson neighbor](Complete-Fold.md#the-last-square).
Indeed each side must have length $2s+1$, but all four corners
are at distance exactly $2s+1$ from that neighbor in the
target, so their pairwise distances must be even. This
finishes the proof.
