# A wheel of exchanges with a smaller set of moving coordinates

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Four branches](Six-Exchange-Paths.md) · [Weighted branch inequality](Weighted-Branches.md#a-direct-inequality-on-the-branches) · [Price formulation](Balanced-Row-Graphs.md#the-price-test)

## The wheel

Let $N$ have $2k+2$ points and take the [two-spare cut](Six-Exchange-Paths.md#a-test-using-only-small-branch-sets). In this section call $k$-sets compatible if they pass the [two-ended recursion](Six-Exchange-Paths.md#testing-an-edge-without-ordering-the-points). Equivalently, with one move allowed at either end, they can be moved to disjoint sets by high unions in exactly as many exchanges as their initial overlap.

Choose a hub $A$ of size $k$ and put $Y=N\setminus A$. Take an odd cyclic list $B_0,\ldots,B_{2l}$ of $k$-sets, $l\ge1$, allowing repeated sets. Require compatibility on each spoke $AB_i$ and each rim edge $B_iB_{i+1}$, indices cyclic. Suppose further that

* $A\cap B_i\cap B_{i+1}=\varnothing$ everywhere,
* for each $y\in Y$, its cyclic membership word on the rim has exactly one equal adjacent pair, either $00$ or $11$.

**Theorem.** This cut permits no saving in any residue with any nonnegative integral point marks. For $l=1$ the two incidence conditions are exactly the once-or-twice rule for the [four-set construction](Six-Exchange-Paths.md#a-test-using-only-small-branch-sets). For every $l$ one can restrict the incidence conditions to points of positive weight for the one-unit marked demand.

First prove the unrestricted-weight assertion. Use the [branch score](Weighted-Branches.md#what-the-two-spare-order-saves) with vertex weights $l$ at the hub and one on the rim, and edge weights one. The maximum is $R=l$. With the hub each chosen rim vertex pays its own spoke penalty. Without the hub the score counts runs of ones on the odd rim, with zero for a constant word. At a point of the hub no consecutive rim entries are one. At a point off the hub the rim has $2l$ changes. Thus all points attain the maximum. The vertex weight sum is $3l+1>3R$, settling $r=k-1$. The left side of (2) there stays fixed and $Q-2R=l+1>0$, so smaller residues are also excluded for this cut.

## A path on the exterior points

Take as vertices all $B$ compatible with $A$ and join compatible $B,C$ with $A\cap B\cap C=\varnothing$. In the bipartite double cover label the copies of $B$ by
$$
                        T(B,0)=B\cap Y,\qquad T(B,1)=Y\setminus B.
$$
The theorem asks for a path from $(B,0)$ to $(B,1)$ for some $B$, changing each coordinate of **$Y$ alone** just once. The path may change several coordinates at once or none at all. Indeed when going to the other side of the double cover, a coordinate changes precisely when its two original memberships agree. The starting and ending labels are complementary. A one-edge path would require compatibility of $B$ with itself, already a successful full path by the recursion.

At a fixed label $T$ the stationary edges are just disjointness between the two collections of allowed inside choices with outside sets $T$ and $Y\setminus T$. One can contract their connected components. From a fixed starting label, orient other edges by strict increase of the set of already changed coordinates, requiring containment of that set. Reachability in this directed acyclic graph is an exact test. Keep the component, since two copies of the same label need not be connected by stationary moves.

## A numerical inequality for every wheel

There is a quantitative form in every band. Take $n>2k$, $1\le r<k$ and the [low sets of a putative saving](Balanced-Row-Graphs.md#the-price-test), with point weights $u_i$ and palettes $P$. Choose any low branches $A,B_i$ with alternating paths on all edges. For each edge $e=CD$ use the number $s_e$ of deletion steps, and put
$$
   z_C=|P(C)|-u(C)+r,\qquad
   \lambda_e=u(C\cap D)-s_e-|P(C)\cap P(D)|.
$$
These numbers are nonnegative by the low demands and the [pair bound](Weighted-Branches.md#a-direct-inequality-on-the-branches). Write $h_y$ for the number of equal adjacent pairs for $y$ around the rim, always odd. Then
$$
\begin{aligned}
 & l+ \sum_e s_e-r(l+1)+l z_A+\sum_i z_{B_i}+\sum_e\lambda_e\\
 &\quad+\sum_i |P(A)\cap P(B_i)\cap P(B_{i+1})| \\
 &\hspace{12mm}\le
    \sum_{y\in Y}u_y\frac{h_y-1}{2}
       +\sum_i u(A\cap B_i\cap B_{i+1}).                         \tag{1}
\end{aligned}
$$

To see this, score every point and every name by the same wheel score. A point of $A$ scores $l$ minus its number of occupied rim edges. A point of $Y$ scores $l-(h_y-1)/2$. A name scores at most $l$ minus its number of occupied rim edges **if present at the hub**, and at most $l$ otherwise. Substitute the definitions in the exact sum of name scores
$$
 l|P(A)|+\sum_i |P(B_i)|-\sum_{CD\in E}|P(C)\cap P(D)|.
$$
The corresponding weighted sum of point scores is $lU$ minus the right side of (1). Subtract $l(U-2r-1)$ and collect terms to get (1).

At $2k+2$ with all branches small and compatible, take $r=k-1$ and $u_i=1+e_i$. The unit parts in (1) simplify to give
$$
\begin{aligned}
  1+l z_A+\sum_i z_{B_i}+\sum_e\lambda_e
  +\sum_i |P(A)\cap P(B_i)\cap P(B_{i+1})|
   \le\sum_{y\in Y}e_y\frac{h_y-1}{2}
                   +\sum_i e(A\cap B_i\cap B_{i+1}).              \tag{2}
\end{aligned}
$$
Indeed $\sum s_e$ counts the point incidences on edges and the weighted sum of branch sizes is $k(3l+1)$. This proves the positive-support version. At equality on the right with one unit, all the displayed nonnegative slack and triple terms vanish. In particular any name shared by the hub and two consecutive rim vertices raises the required cost.

## The same exterior palettes throughout

For the last setting work inside the actual names outside $P(A)$. Their set $D$ has size $e(Y)+2-z_A$. Write $U_B=P(B)\setminus P(A)$. Then
$$
                  |U_B|=e(B\cap Y)+1+z_B+\lambda_{AB}.
$$
At a stationary edge the exterior point sets partition $Y$ and $B,C$ are disjoint. Thus the two residual palettes are disjoint and their lower bounds sum to $e(Y)+2$. All their slacks and $z_A$ vanish. They partition $D$. On the double cover read $U_B$ at $(B,0)$ and $D\setminus U_B$ at $(B,1)$. The reading is **constant throughout a stationary component**. This argument also works when the capacities are rational.

The open question is to force a wheel for some hub, or to use the common residual palettes on different components and different hubs. The graph criterion allows a coordinate of the hub to move many times around the rim. The one-use condition survives on the $k+2$ exterior coordinates.

## Two extreme choices can both be misleading

A hub with the most high extensions may have **no rim edge at all**, even with a unique maximum. The same holds for a unique minimum. Here is an infinite family with explicit wheels at other hubs.

Let $k\ge5$ be odd, let $S$ have size $k$ and declare a middle set high when its $S$-count has a prescribed parity. This gives opposite signs at complements. Every hub other than $S$ has unused points of both types, so has at least one extension of each sign. The hub $S$ has all extensions high in the odd case and none high in the even case.

In the odd case a compatible spoke $S,B$ must have $b=|B\cap S|\le1$. Indeed every move removes a point of $S$ and inserts a point outside $S$. An end can move only once, and at overlap two only the $S$ end can start. For any putative rim edge $B,C$ write $c=|C\cap S|$ and $p=|B\cap C|$. Its common points are outside $S$ by the hub condition. Just $p-k+2+b+c$ points outside $S$ are available for insertion, so at least $k-2-b-c$ insertions must come from $S$. After inserting from $S$ the same end can use only exterior insertions, and an end of initial count one can never insert from $S$. This permits at most $2-b-c$ such moves.

In the even case the hub cannot move. A positive overlap would require moving at $B$ from an even count to an odd count at which no further move is possible. Thus the spokes are disjoint from $S$. Between two such spokes both ends can insert only outside $S$, leaving the same shortage of $k-2$ points. This part holds from $k=3$.

### An exact test for a parity edge

Use any odd-sized $S$. For a pair of positive overlap let $D_t,E_t$ count common and unused points of each type $t$ (inside or outside $S$). Choose a nonempty subset of the two ends to move, and assign each active end a last deletion type. Write $I_t$ for the number of active ends whose **initial** high union requires insertion type $t$, and $L_t$ for the assigned last counts. Compatibility is exactly the existence of such choices satisfying
$$
             L_t\le D_t,\qquad D_t+I_t-L_t\le E_t
                      \quad\text{for both types}.
$$
After the first move at an end its next high union requires the type of the point just removed there. Thus these are the insertion totals. Conversely reserve distinct last deletions, distribute all remaining deletions arbitrarily among active ends, and supply the indicated insertions in order. The available sets of points do not compete across types.

### A count-preserving construction

A more general rule gives wheels in **both** examples. In the [four-branch test](Six-Exchange-Paths.md#a-test-using-only-small-branch-sets) suppose that for every pair $A,B$ the common points can be injected into the unused points so that the sign of a middle set on the word is unchanged by each matched exchange. Only constancy on that word matters. In particular for any signing by counts in classes $D_j$ it suffices to have
$$
                   |A\cap D_j|+|B\cap D_j|\le |D_j|
                   \quad\text{for each class and pair}.
$$
Match common points to unused points in the same class. Of the two unused points left over, insert one first and omit the other. The entire middle word is constant.

This works for any such signing with at most four classes of odd size. The number of odd classes must be two or four, since taking half of every class would give a set and its complement with identical counts. Divide each class into pairs and at most one singleton. Use four branch indices. Normally assign the two points of each pair to a perfect matching of the indices, one point to both ends of each matching edge. Each branch receives one point per pair. With four singletons give each to a different branch. With two singletons give them to branches 1 and 2. Take one of the point pairs out of the matching construction and give its two points singly to branches 3 and 4. In both cases each branch has size $k$, each point occurs once or twice and every pair obeys the count bound. The perfect matchings of different point pairs are free choices.

## Finding and checking a wheel

Run `leancap-run python3 -B exchange_wheels.py audit`. The [program](exchange_wheels.py) compares the reducing recursion to direct orders of points and the contracted search to literal rim walks, tracking equalities separately. It checks each returned certificate by replaying all moves. The two searches agreed on every hub of all 8 signings at $k=1$ and all 1,024 at $k=2$. All those hubs work. At $k=3$ they agree on all 56 hubs in each of the two parity examples, with 55 and 56 successes respectively for even and odd high. The audit also checks the two failed extreme hubs and explicit triangular rims elsewhere at $k=5$.

The `parity 5` command prints a signing, failed hub and certificate as three fields of a JSON object. Add `--even-high` for the other version. The `find SIGNING` command takes a JSON file with fields `k` and `high`, the latter a list of middle sets on points $0,\ldots,2k+1$. It returns a certificate or `null` for the absence of a rim of length at least three. Add `--hub` and the $k$ point numbers to restrict the search. Use `check SIGNING CERTIFICATE` with the two JSON files separately. A one-edge path excluded by this search remains a sufficient direct path certificate.
