# The first five units of excess

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Two local units of deficit](Two-Unit-Deficit.md#the-theorem) ·
[Three and four units](Opposite-Slices.md#two-distances)

## Result

In a complementary monotone extension of a saving at
demand $1+e(C)$ on $KG(2n,n-1)$ write $E$ for the
palette distance minus the weight of the symmetric
difference. Let $r,q,t$ be the least distances attaining
excess at least three, four and five, respectively. All
exist by [the local theorem](Two-Unit-Deficit.md#the-theorem)
and the relation $E(X,Y^c)=3-E(X,Y)$.

In a minimizing extension, for the sum of Hamming distances
over exchanges, we have
$$
                         q+1\le t\le n-2 .
$$
Equivalently some pair at distance **at least two** has
deficit at least two. Without minimization the only
possibility at $t=n-1$ requires an optional name changing
on at least $(n-1)^2$ of the $n^2$ exchanges at a vertex.

Equalize point weights to $s$ by adding stars, preserving
$E$. We have $n\ge7$ by [strict localization](Strict-Half.md#strict-localization).
Use [the signed lists](Signed-Intervals.md#separation-by-the-departing-and-arriving-points),
with $z(X)=|P(X)|-sn-1$.

## A zero on the exterior

Take $X=IK,Y=JK$ at distance $t$ with $E(X,Y)\ge5$.
Write $V$ for the complement of $I\cup J\cup K$ and
$m=n-t=|K|=|V|$. Each first and last step of this
interval is full, changes only distinguishing names, and
leaves excess four on the remaining $t-1$ steps. This
follows from the one-step bound and minimality. It gives
$E(X,Y)=5$ and $q<t$.

Put $Z=Y^c=IV$. Thus $E(X,Z)=-2$.
For $i\in I,j\in J$ consider the two full steps
$$
            X_{ij}=X-i+j,\qquad Z_{ij}=Z-i+j.
$$
Write $D_i,G_j$ for losses and gains at $X$ and
$H_i,F_j$ for those at $Z$. They are full lists and
lie on names on which $X,Z$ agree. For $i\ne h,j\ne l$
the changes on steps $X_{ij},Z_{hl}$ are disjoint,
since otherwise the pair $X_{ij},(Z_{hl})^c$ would have
excess at least $5-2+2=5$ at distance $t-2$.

Thus the common lists $A_i=D_i\cap H_i$,
$B_j=G_j\cap F_j$ are pairwise disjoint, of sizes at
most $s$. For example $A_i\subseteq D_i\setminus D_h$,
and $D_i,D_h$ have equal sizes and symmetric difference
at most $2s+1$. Put $u_i=s-|A_i|$, $v_j=s-|B_j|$.
For equal cells the symmetric difference of the changes
has size $2(1+u_i+v_j)$, and therefore
$$
                       E(X_{ij},Z_{ij})=2u_i+2v_j .          \tag{1}
$$
At $m<q$ this gives $u_i+v_j\le1$, since excess at
distance $m$ is at most three. At $m=1$ **all lists
are full** by the edge bound.

Whenever any list is full we may assume both $X,Z$ have
offset one. Indeed the
[full-list centering argument](Signed-Intervals.md#one-full-list-centers-both-endpoints)
only needs full first steps, separation across different
rows and columns and the single full common list.
It gives both offsets in $\{0,1\}$, equal here by the
even distance between the palettes. Complement both and
interchange the roles of $I,J$ if necessary.

## Saturation one level below the two starts

Suppose $t=n-1$. Write $K=\{a\}, V=\{b\}$.
In the orientation just chosen, $G_j=F_j=B_j$,
$D_i=A_i+L$, $H_i=A_i+R$. Indeed an extra in
$D_i$ avoids all $A_h$ and all $H_h$ by the
intersection rules. Two different extras on this
side would give distance $2s+2$ on an exchange.
The other side works identically, and $L\ne R$.

Let $C=P(X)\cap P(Z)$. It has size $st+3$ since
$D(X,Z)=2s-2$ and both palettes have size $sn+2$.
It contains the $A_i$ and $L,R$. On the step from
either side the same $B_j$ is gained, so
$$
       P(X_{ij})\cap P(Z_{ij})
         =\big(C\setminus(A_i\cup\{L,R\})\big)\cup B_j .
$$
The right side has size $st+1$. This is exactly the
demand at the common subset $I-i+j$. By monotonicity
the displayed intersection is its palette.

Consequently $P(I+j)$ contains $(C\setminus\{L,R\})
\cup B_j$ by varying $i$. Also
$P(I+j)\subseteq P(X+j)\cap P(Z+j)=C\cup B_j$,
since both gain lists are full. If $P(I)$ contains
both $L,R$, then
$$
                         P(I+j)=C\cup B_j
$$
for **every** $j$. Two such palettes gain $s$ names
from each other on an exchange. But their offset is
two, allowing at most $s-1$ gains.

Thus, say, $L\notin P(I)$. Every other immediate
subset of $X$ also omits $L$ by the full steps.
This name changes on at least $t^2>n^2/2$ exchanges
at $X$. The [complementary modification](Single-Restoration.md#minimizing-the-sum-of-distances)
strictly improves the objective, as claimed.
