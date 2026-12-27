# A three-unit witness within half the diameter

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The shortest interval](First-Excess.md)

In the [same setting](First-Excess.md#a-witness-within-half-the-diameter-plus-one)
the shortest distance $r$ with three units of excess satisfies
$$
                         3\le r\le\lfloor n/2\rfloor .
$$
This includes all parities. For a list of $2sn+3$ labels it
also forces a pair at distance at most $\lfloor n/2\rfloor$
with **at least three units of excess**, and by complementing
one endpoint a pair at distance at least $\lceil n/2\rceil$
with **nonpositive excess**.

Suppose $r>t=n-r$. Use the notation of the preceding proof.
Its [exterior pair](First-Excess.md#the-first-and-last-exchanges)
has distance $t$ with excess at least two, so $t\ge2$.
All $a_{ij}=1$, giving the
[row and column lists](First-Excess.md#rigidity-when-all-cells-have-difference-one),
the three remaining names $L,R,M$ in $U$ and the added parity bit $h$.
For $f'$ write
$$
                K(P,Z)=s d(P,Z)+1-D'(P,Z)/2 .
$$
By (2) there $K(P,Z)\ge0$ for $d(P,Z)<r$ and $K(P,Z)\le0$
for $d(P,Z)>t$.

## Keeping the boundary distances

Suppose $Z$ contains some but not all points of each of $I,J$,
and suppose $a=d(X,Z)$ and $b=d(Y,Z)$ both lie in the
**closed** interval $[t,r]$. Write $p=|I\setminus Z|$ and
$q=|J\cap Z|$ for this calculation. We claim that the
$A_i$-lists of $f'(Z)$ are entirely present for $i\notin Z$
and entirely absent for $i\in Z$, and the $B_j$-lists are
entirely present for $j\in Z$ and absent otherwise. We also have
$$
 \begin{aligned}
                 L(Z)+h(Z)&=1-K(X,Z),\\
                 R(Z)+h(Z)&=1+K(Y,Z).
 \end{aligned}                                                     \tag{1}
$$

For $i\in Z,j\notin Z$ the distance from $Z$ to $X-i+j$
is $a+1>t$. Use $|f'(Z)|=2sa+2-2K(X,Z)$ and the lower
distance bound $D'(Z,X-i+j)\ge2s(a+1)+2$. This gives
$$
       |f'(Z)\cap(A_i\cup B_j\cup\{L,h\})|\le1-K(X,Z).
$$
For $i\notin Z,j\in Z$ the distance is $a-1<r$ and the upper
bound gives an intersection at least $2s+1-K(X,Z)$.
Together these give the first equality of (1) and the
claimed values on all lists. The same calculation from $Y$
uses the complements of $R,h$ and gives the second equality.

Suppose in addition $p=q$. Since
$D'(X,Z)-D'(Y,Z)=2|f'(Z)\cap U'|-|U'|$ and $a-b=2p-r$,
$$
      |f'(Z)\cap U'|=2sp+2-K(X,Z)+K(Y,Z).
$$
Subtracting the $2sp$ list entries and using (1) gives
$$
                            M(Z)=h(Z).                            \tag{2}
$$

## Two neighboring exterior choices

Let $\beta$ denote the choice of exterior points made by
$\lfloor t/2\rfloor$ exchanges from $X\cap Y$ to the complement
of $X\cup Y$. In $I\cup J$ take the connected graph $\mathcal C$
of all $r$-sets obtained from $I$ by exchanging
$\lfloor r/2\rfloor$ or $\lceil r/2\rceil$ points for points
of $J$. This graph is closed under complementation within
$I\cup J$. Each rank is a product of two Johnson graphs, and
if there are two ranks they are connected by exchanges.

For $Z=\beta\cup C$ with $C\in\mathcal C$, both distances are
in $[t,r]$ since $\lfloor r/2\rfloor\ge\lceil t/2\rceil$,
and $p=q$. Along each step in $\mathcal C$ the lists already
spend $2s$ changes. By (2) a change in the parity bit also
requires a change in the original label $M$. If parity stays
fixed, the original distance is even and at most $2s$. Therefore
**all original labels except the lists and $M$ are constant**
on $\mathcal C$ for each fixed $\beta$.

Write $m_\beta$ for the bit $M$ there. On complementary $C,\bar C$
the lists contribute $2sr$ and $r>t$, so (2) of the preceding
proof requires at least two further changes in $f'$. Thus
$m_\beta$ is opposite at complements.

Choose adjacent exterior choices $\beta,\gamma$, possible since
$t\ge2$. There exist $C,D\in\mathcal C$ such that
$$
           d(C,D)\ge r-1,\qquad m_\beta(C)=m_\gamma(D).
$$
If the two functions differ at $C$, take $D=\bar C$.
Otherwise they agree everywhere and are nonconstant. Take
neighbors $C,C'$ where they change, and put $D=\overline{C'}$.

Now $d(\beta\cup C,\gamma\cup D)=1+d(C,D)>t$.
In $f'$ the lists account for $2s d(C,D)$ changes, and neither
$M$ nor $h$ changes. The remaining original labels must therefore
differ in at least $2s+2$ positions. But they depend only on
the exterior choice, so already differ by that much on the
single exchange from $\beta\cup C$ to $\gamma\cup C$.
This contradiction proves the bound.
