# A simultaneous test on four sets and six paths

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Graph price test](Balanced-Row-Graphs.md#the-price-test) · [Two-spare paths](Two-Spare-Paths.md#a-tight-path-version)

Write $m=k+1$, $N=[2m]$. Color the $m$-sets low and high with opposite colors at complements. Call every $k$-set low and every $(k+2)$-set high. For a saving this is the [cut from the actual palettes](Cut-Paths.md#an-integer-inequality-on-every-path).

## A test using only small branch sets

Choose **four $k$-sets** $B_1,B_2,B_3,B_4$ so that each point occurs once or twice. Thus four points occur once. For each of the six pairs $A,B$ independently put $p=|A\cap B|$. Order the common points $x_1,\ldots,x_p$ and the points in neither set $y_0,\ldots,y_{p+1}$. Form the $m$-sets
$$
 X_t=(A\setminus\{x_1,\ldots,x_t\})\cup\{y_0,\ldots,y_t\},
                    \qquad 0\le t\le p.
$$
Require that the word $X_0,\ldots,X_p$ has **all its high visits before all its low visits**, allowing either color to be absent. Reversal and complementation interchange the roles of $A,B$. At $p=0$ there is no restriction.

**Theorem.** If all six tests succeed on the same four sets, the cut forbids every marked saving in rank $k$ on $2k+2$ points. The orders in the six tests may be chosen independently. At $p=1$ failure means exactly that all three extensions of $A$ and all three extensions of $B$ by a point in neither set are low. Indeed $X_0$ and $X_1^c$ use two distinct such points, and a single high extension at either end suffices.

To prove the theorem choose an index $t$ so all earlier visits are high and all later ones low. From $A$ insert $y_j$ and delete $x_{j+1}$ for $j<t$. Then insert $y_t,y_{t+1}$ together. For $j=t+1,\ldots,p$ delete $x_j$ and insert $y_{j+1}$. The result is $B^c$. The sizes alternate between $k$ and $k+1$ up to the double insertion and between $k+2$ and $k+1$ afterwards. The visited middle sets are exactly the prescribed ones other than $X_t$. Thus these are alternating paths of length $2p+1$ as in the [subdivision theorem](Balanced-Row-Graphs.md#independent-exchanges-after-one-joint-choice). Conversely any such path has one double insertion and otherwise single moves. Order the two points of the double arbitrarily to fill the skipped visit. Its sign is immaterial since all earlier visits are high and all later ones low.

Use $H=K_4$, which has independence number one and defect two. The condition on branch memberships is exactly (5) there. We have $\sum p=2k-2$ since each twice-used point pays into one pair. The subdivided graph has independence number $a=2k-1$ and
$$
                         a-2(k-1)=1.
$$
Consequently (6) holds in every residue $0\le r<k$. Equivalently the graph has $4k$ vertices, each point occurs $2k-1$ times and each name can occur at most $2k-1$ times.

### Testing an edge without ordering the points

The same condition has a two-ended recursion. Mark every disjoint pair successful. At a pair $A,B$ of positive overlap, use one of the following moves on either side. Choose $x\in A\cap B$ and $y\notin A\cup B$ with $A+y$ high and replace $A$ by $A-x+y$. The pair succeeds exactly when some move leads to success.

Indeed a successful word beginning high permits the first move from $A$. If it begins low it ends low, so reverse and complement the word and start from $B$. Conversely a move prepends a high visit to the shorter word, or appends a low visit if it works from $B$. In particular all middle extensions by exterior points on both sides of a failing pair of minimum positive overlap are low.

Equivalently put edges between $k$-sets at one exchange whose union is high. The pair passes precisely when the least sum of distances from $A,B$ to two disjoint $k$-sets in this graph is $p$. In one move overlap drops by at most one and equality requires exactly a move of the recursion.

## A rectangular choice

One may start with four single points $b_i$, one in $B_i$ only. Partition the other $2k-2$ points into four cells of a two-by-two array. Give the two rows and the two columns $k-1$ points each, and attach the four different single points. The two tests between parallel lines are free. The four other paths use just the cell sizes as their values of $p$. In particular one can ask only for lengths $\lfloor(k-1)/2\rfloor$ and $\lceil(k-1)/2\rceil$ on this array. The open issue is obtaining the four required words on **one** array.

## All defect-two possibilities

Here is the complete choice of lengths if one allows middle branch sets as well. This describes the connected $\alpha$-critical graphs of defect two by Andrásfai's theorem as stated [here](Balanced-Row-Graphs.md#removing-all-inessential-edges). Use arbitrary low branch sets $A_i$ with the same once-or-twice rule. Let $t$ be the number of middle branch sets. For a pair $A,B$ put $p=|A\cap B|$ and $b=|A|+|B|-2k$. In a length $2s+1$ alternating path the $s$ deletions use $p$ points and the $s+1$ insertions use $p+2-b$. Therefore
$$
             s\le p-[b=2],\qquad
             \sum p=2k+t-2 .
$$
A negative upper bound forbids the pair. For the hardest residue $r=k-1$ we need $\sum s\ge2k-2$. So $t=4$ is impossible. For $t=0,3$ every pair must attain its bound. For $t=1,2$ at most one pair may lose a single unit.

A single edge ($s=0$) requires disjointness. In particular two middle branches meeting once have no path, even though the upper bound is zero. At the bound the following are all the move types.

| Branch sizes | Length | Moves |
|---|---:|---|
| $k,k$ | $2p+1$ | One double insertion as above |
| $k,k+1$ | $2p+1$ | All single, all middle visits high going from the small branch to the complement of the large one |
| $k+1,k+1$ | $2p-1$ | One double deletion, all other moves single |

In the last row the middle visits are low before the double and high after it. For the allowed one-unit loss use the same insertion and deletion totals with one fewer step of each type, always checking the signs of the intermediate sets. These conditions together with the existence of the indicated paths suffice by the subdivision theorem. They do not assert the existence of such a configuration in every signing.
