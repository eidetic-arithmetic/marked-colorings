# Exact price of the intervals of one cyclic order

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Balanced graph test](Balanced-Row-Graphs.md#the-price-test) · [Two-spare exchanges](Six-Exchange-Paths.md#a-test-using-only-small-branch-sets) · [Palettes at three changes](Three-Spare-Paths.md#paths-with-three-changes)

Let $m=k+1\ge3$. On $2m$ points take an antipodal middle-layer cut, writing **high** for the small palette side, as in the graph test. All $k$-sets are low. Fix a cyclic enumeration $v_0,\ldots,v_{2m-1}$. Use indices modulo $2m$ and define
$$
 M_i=[i,i+m),\quad K_i=[i,i+m-1)=M_{i-1}\cap M_i,\qquad
 h_i=[M_i\text{ high}].
$$
Intervals stand for the points at their positions. The number $g$ of changes of $h$ in any $m$ steps is odd and independent of the starting position. Every Johnson geodesic to a complement arises this way, by listing the departures and then the arrivals.

## The optimum and two cycles attaining it

Allow just the rows $K_i$ and the low $M_i$. Among [balanced graphs](Balanced-Row-Graphs.md#the-price-test) on these rows, writing $a$ for the independence number and $d$ for the defect,
$$
 \boxed{\displaystyle
     \max a/d=a_*:=m-\frac{g+1}{2},\qquad
     \min\beta=2+\frac1{a_*}.}
$$
Here the minimum denotes the mass in the [linear test](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question) restricted to these rows. In particular **no single cyclic order with three or more changes certifies the strict inequality for $r=k-1$**, even with arbitrary repetitions or weights.

Let $F$ consist of the $g$ points $v_i$ at which $h_i=0,h_{i+1}=1$. Consecutive differences and complementation give
$$
      |M_i\cap F|=(g+1)/2-h_i,\qquad
      |K_i\cap F|=(g-1)/2+[h_{i-1}=h_i=0].
$$
Indeed the incoming point of an exchange lies in $F$ just for a high-to-low change, and the departing one just for a low-to-high change. There are $2a_*+1$ points outside $F$. Every allowed row contains at most $a_*$ of them. Counting gives $(2a_*+1)a\le a_*(2a+d)$.

For the opposite bound keep exactly the gaps before points outside $F$, thereby partitioning the circle into $2a_*+1$ nonempty blocks. From every kept index $i$ go to $j=i+m-h_i$. The terminal index is kept, since $h_j=1$ when $h_i=0$, and $h_{j+1}=0$ when $h_i=1$. The interval $[i,j)$ is low and contains exactly $a_*$ kept indices by the counts above. Thus all $a_*$-block windows are low. This gives [a defect-one graph](Balanced-Row-Graphs.md#defect-one-is-a-circular-partition).

Reverse the order for a second cycle. Averaging the two cycles gives weights
$$
  t_i=(h_{i-1}+h_i)/2\quad\text{on }K_i,\qquad
  b_i=(1-h_i)(2-h_{i-1}-h_{i+1})/2\quad\text{on }M_i .
$$
Indeed the first cycle takes $K_i$ whenever $h_i=1$ and $M_i$ whenever $h_i=h_{i+1}=0$. The reverse uses $h_{i-1}=1$ and $h_i=h_{i-1}=0$, respectively.

## Which names can be tight

Extend any intersecting selection of rows to a maximal intersecting family of nonempty subsets. Its readings $z_i$ on $M_i$ satisfy $z_{i+m}=1-z_i$. Its reading on $K_i$ is at most $\min(z_{i-1},z_i)$. Write $\nu$ for the odd number of changes of $z$ in $m$ steps.

The total weight of the selection in the average of the cycles is at most
$$
                     m-g+(g-\nu)/2=a_*-(\nu-1)/2.                 \tag{1}
$$
Indeed the $b$ terms give half the sum of the endpoint readings on low-low edges. There are $m-g$ such edges. Replace those sums using the complementary high-high edges. After subtracting $m-g$ the contribution per edge is at most
$$
   t_i\min(z_{i-1},z_i)-\tfrac12h_{i-1}h_i(z_{i-1}+z_i).
$$
Pair opposite edges. A same-sign pair contributes $-[z_{i-1}\ne z_i]/2$, a changing pair $[z_{i-1}=z_i]/2$. This proves (1).

Every selection of maximum weight therefore reads as **one point** on all middle windows, for every maximal extension. A word with $\nu=1$ has exactly $m$ successive ones, which uniquely determine this point. On all $K_i$ with $t_i>0$ the selection itself must be precisely point membership, since all upper bounds with positive weight are attained.

## Comparing witnesses outside the order

Now take $g=3$, $m\ge4$, and suppose a saving with demands $1+e(S)$ and $e(N)+3$ names induces this cut. One may use rational point weights $e_i\ge0$ and rational masses of names provided the same low and high bounds hold. We have $a_*=k-1$, so equality is forced in the price test on both cycles. Each name follows a unique point on the middle windows. Put the names following point $x$ into $C_x$.

There is a same-sign step. The [three-change Hamming equalities](Three-Spare-Paths.md#paths-with-three-changes) give $|P(M_i)|=e(M_i)+2-h_i$ throughout. To see the propagation directly, equality on a same-sign edge forces both bounds to be tight at these values, and equality on a changing edge forces the two offsets to sum to three. Each exchange pays $e_{v_i}+e_{v_{i+m}}$ changes plus one for a sign change. Its losses and gains are exactly the two point classes at the departure and arrival. Their difference is fixed by the palette sizes. Hence
$$
             P(M_i)=\bigsqcup_{x\in M_i} C_x,\qquad
             |C_x|=e_x+[x\in F].
$$
For an active row $K_i$ ($t_i>0$) we have the full corresponding union of classes. On an inactive one we can miss at most one unit of that union by the demand and the count of $F$. In either case write the missing set as $D_i$.

For **every** pair $K_i,K_j$ passing the [two-ended exchange test](Six-Exchange-Paths.md#testing-an-edge-without-ordering-the-points), even by witnesses outside this order,
$$
 \left|(D_i\cup D_j)\cap\bigsqcup_{x\in K_i\cap K_j} C_x\right|
                          \ge |F\cap K_i\cap K_j|.                \tag{2}
$$
This follows by subtracting the [intersection bound](Weighted-Branches.md#what-the-two-spare-order-saves) from the mass of the common classes. All these inequalities use the **same** missing set for each row.

For example take a low run $M_0,\ldots,M_{r-1}$, with preceding and following high runs of lengths $q,p$. Then $q+r+p=m$. Choose $1\le t<r$ and suppose $K_t$ is compatible both with $K_j$ for $-q\le j\le0$ and with $K_l$ for $r\le l\le r+p$. Both latter rows are active. The first overlap contains $v_{r-1}\in F$ and the second contains $v_{m-1}\in F$. In the integer indexing across these three runs, the overlaps are $[t,j+m-1)$ and $[l,t+m-1)$ respectively. Thus the entire missing unit in $D_t$ must belong to the classes on $[l,j+m-1)$. In particular
$$
                              l-j\le m-2 .
$$
The two extreme tests at $j=-q,l=r+p$, or either moved inward by just one position, rule out a saving. The two exchange witnesses do not have to use the same order.

## Where stationary edges occur

The following three events are equivalent on the whole signing.

1. Some hub has a [stationary edge](Exchange-Wheels.md#a-path-on-the-exterior-points).
2. Three pairwise compatible $k$-sets cover $N$ with empty triple intersection.
3. Some cyclic order has $g\le3$.

The first gives the second. For the converse take a triple $A,B,C$ as in 2. In a successful reducing move on $A,B$, say $A'=A-x+y$, the point $x$ is outside $C$ and $y$ belongs to $C$. The new triple still covers with empty triple intersection. The inverse move is legal on $A',C$ since $A'+x=A+y$ is high. Hence all three compatibilities persist. Reduce until two branches are disjoint. They give a stationary edge at the third.

Let $B,C$ be a stationary edge at $A$. Reverse a successful middle word for $A,B$, exchange its final extension of $A$ for the initial extension on $A,C$, then follow the latter word. This is a geodesic. The two exterior pools are $C\setminus A$ and $B\setminus A$, and $A\cap B,A\cap C$ are disjoint. Its length is $|A\cap B|+1+|A\cap C|=m-2$. Its word is low, high, low in successive runs, allowing empty runs. Complete by two exchanges. At most four changes are possible and the number must be odd.

Conversely rotate an order with $g\le3$ so that a change is omitted from a segment of $m-2$ steps. Complement the segment if needed so that a two-change word starts low. Choose an edge splitting its word into a low-then-high prefix and a high-then-low suffix, with the edge between the two pieces. This is possible also for zero or one change. Write $A$ for the intersection across that edge, $X,Z$ for the endpoints of the segment, and $r,s$ for its two unused points. Set
$$
                 B=N\setminus(X+r),\qquad C=N\setminus(Z+s).
$$
Then $B,C$ are disjoint and cover $N\setminus A$ since $X\cap Z\subseteq A$. The reversed prefix and forward suffix are exactly the middle words for $A,B$ and $A,C$, with $r,s$ respectively the omitted exterior points. This proves 1.

In a wheel of more than $k+2$ rim vertices some consecutive pair must cover the exterior of the hub. Indeed each exterior point can be missed on at most one rim edge. Thus such a wheel already forces 2. A wheel can have much shorter length, so this does not make a three-change order a prerequisite for using a wheel.
