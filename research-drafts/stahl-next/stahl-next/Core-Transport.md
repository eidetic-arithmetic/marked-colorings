# Common names move along the central high component

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[The signed cost test](Signing-Costs.md#three-is-the-strict-threshold) · [Intersection transport in arbitrary bands](Meet-Transport.md#forcing-a-lost-intersection)

For every antipodal signing of the full middle layer there is a high path whose endpoint sets meet in one point. No shortest-path qualification is needed. In a fractional saving, *every* such path must incur a unit of slack on specified transverse edges. In particular every full signing in which all neighbor comparisons are tight is excluded. There is also a strengthening of the minimum-price test when some comparisons have positive slack.

## The central high component always exists

Color the Johnson graph of the $m$-sets of $2m$ points high and low with opposite colors at complements. Contract the connected monochromatic components to vertices, simplify parallel edges and omit loops. The resulting graph is a tree.

Indeed every Johnson cycle is a sum of triangles over the two-element field. One proof uses the hypersimplex
$$
                        0\le x_i\le1,\qquad \sum x_i=m .
$$
Its vertices are the incidence vectors of the $m$-sets since two fractional coordinates could be varied oppositely. Every proper face fixes some coordinates to zero or one, by the defining inequalities. A positive-dimensional face with $j$ unfixed coordinates has dimension $j-1$. Thus the edges give precisely the Johnson graph and every two-face is a triangle. The cycle assertion follows by cellular homology since the polytope is contractible. Now every triangle projects to zero in the edge space of the contracted graph, since at most two colors occur. Every cycle of the contracted graph lifts to a closed walk by joining the crossing edges inside the successive components. Its projection must therefore also be zero. This proves the assertion by connectedness.

Complementation acts on this finite tree, interchanging the two colors. Its center is a vertex or an edge, fixed as a set by every automorphism, as seen by successively removing the leaves. No vertex can be fixed, so the center is an edge between one high component and its complementary low component. Lift this edge to adjacent entries $X,Z$ with $X$ high. Then $X$ and $\bar Z$ lie in the same high component and meet in one point.

## Transport of the common names

Let $m=k+1$ and suppose complementary increasing palettes have total mass $2ms+3$, site lower bound $ks+1$ and high upper bound $ms+1$. For each high $X$ put
$$
                  L_X=\bigcap_{x\in X}P_{X-x}.
$$
The missing portions in $P_X$ have total mass at most $m(|P_X|-ks-1)$. Consequently
$$
                  |L_X|\ge1+(m-1)(ms+1-|P_X|)\ge1.                \tag{1}
$$
For adjacent middle entries $Y,Z$ put $e(Y,Z)=|P_Y\cap P_Z|-(ks+1)\ge0$.

For a directed high edge $X\to Y$, write $U=X\cup Y$ and for each $i\in X\cap Y$ use the transverse comparison $Y,Z_i$ with $Z_i=U-i$. Then
$$
               |L_X\setminus L_Y|\le\sum_{i\in X\cap Y}e(Y,Z_i).   \tag{2}
$$
In fact $L_X\subseteq P_{X\cap Y}\subseteq P_Y$ and $L_X\subseteq P_{X-i}\subseteq P_{Z_i}$. Hence any loss at the face $Y-i$ comes from $(P_Y\cap P_{Z_i})\setminus P_{Y-i}$, of mass at most the indicated excess. The remaining face $X\cap Y$ loses nothing.

For any high path $X_0,\ldots,X_t$ whose ends meet in one point, the two endpoint lists are disjoint. Delete that common point at the first end to obtain a site disjoint from the entire final set. More generally the endpoint lists are disjoint if the ends meet in two points, by deleting one of these points on each side. By (1) and (2),
$$
    \sum_{j=1}^t\sum_{i\in X_{j-1}\cap X_j}
             e(X_j,(X_{j-1}\cup X_j)-i)\ \ge\ 1 .                 \tag{3}
$$
The list need not be carried all at once by any of the intermediate faces. The estimate just adds the losses of the original names.

## A strengthening of the signed cost test

Write $D$ for Hamming distance and $h$ for the original signing. Put on each projective Johnson edge
$$
               \sigma_e=2s+\delta_h(e)-D(e)\ge0.
$$
For a transverse comparison $Y,Z$ with $Y$ high, if $Z$ is high then $2e(Y,Z)\le\sigma_e$ by adding the two upper bounds on palette size. If $Z$ is low, $e(Y,Z)+e(\bar Y,\bar Z)=\sigma_e$. Thus (3) implies that the transverse loads of each directed path have scalar product at least one with $\sigma$, counting an occurrence with weight $1/2$ for same-color comparisons and one for opposite-color comparisons. Use the projective edge shared by a comparison and its complement.

Take any nonnegative signed-comparison weights $w$ with minimum payment $R$, attained by every point, and price $W$ for the given signing. The edge weights sum to $mR$. Summing the payment lower bound over names gives
$$
                          \sum_e w_e\sigma_e\le W-3R .             \tag{4}
$$
If directed high paths as above, with masses $z_P\ge0$, have total transverse load bounded by $w$ on every edge, (3) and (4) therefore give
$$
                              W\ge3R+\sum_P z_P .                  \tag{5}
$$
So any strict violation of (5) excludes every fractional saving. When combining paths one may keep separate counts for the two complementary orientations of each opposite-color edge and use the larger of the two aggregate counts. This follows from the exact sum of the two excesses. For same-color comparisons both orientations of a directed high edge use the high representative.

For example a complementary geodesic changing signs exactly three times gives $W=3R$. Any edge in its support has zero slack. More generally the union of supports of **all** equality systems with $W=3R$ has zero slack. Consequently no high path with ends meeting in one point can have every transverse comparison covered by this union. This needs no condition on the longitudinal comparisons of the path. The tree assertion guarantees at least one high path to test on every full signing. In particular coverage of every projective edge suffices.

The proof of the path inequalities works also for partial lists wherever the required high and low readings have been specified. Only the existence assertion at the start uses a full signing.

## A sharper inequality depending only on the excess length

The path need not pay for all transverse directions. If its length exceeds $m-1$ by $g$, one can keep just $g$ runs of individual points, with corrections on longitudinal edges. In particular at excess one the entire positive charge is on the transverse comparisons of one point along a single interval. The reverse path gives a second test.

Write $X_0,\ldots,X_L$ for the high path, $X_0\cap X_L=\{p\}$, and
$$
       X_j=X_{j-1}-x_j+y_j,\quad U_j=X_{j-1}\cup X_j,\quad
       e_j=e(X_{j-1},X_j),\quad \tau_j=ms+1-|P_{X_j}|.
$$
Use the following $L+1$ starting indices. At index zero track $p$ and at index $h\ge1$ track $y_h$. Write $i_h$ for the tracked point. Let $b_h$ be the first step after $h$ that removes $i_h$, or infinity if there is none. Write $J$ for the permanent indices $b_h=\infty$ and $I$ for the others. Exactly $m$ indices are permanent, one for each final point. A point present throughout can only be $p$, so the initial index handles precisely this possibility. In particular $L\in J$ and $|I|=L+1-m=g$.

Then any saving requires
$$
 1+\sum_{h\in J\setminus\{L\}}\tau_h
      +\sum_{h\in J\setminus\{0\}}e_h
 \ \le\
 \sum_{h\in I}\left(e_{b_h}
       +\sum_{j=h+1}^{b_h-1}e(X_{j-1},U_j-i_h)\right).           \tag{6}
$$

To prove it, assign every name in the final palette to the start of its final uninterrupted run of use on this path. At index zero the assigned names must be absent from $P_{X_0-p}$ because this site misses the final set. At index $h\ge1$ they are new arrivals, hence absent from $P_{X_h-i_h}$ by increase. Thus the mass assigned to any index is at most $s-\tau_h$, with an additional subtraction of $e_h$ when $h\ge1$ since new arrivals are outside the entire preceding palette.

Use this upper bound at the permanent indices. At a temporary index $h$, follow the assigned names until $b_h$. If one first appears in the moving face $P_{X_j-i_h}$ at an internal step $j$, then it belongs to both $P_{X_{j-1}}$ and $P_{U_j-i_h}$ but not their common face palette $P_{X_{j-1}-i_h}$. The mass of such names is bounded by the corresponding transverse excess. All remaining assigned names are present on both ends of the departure step $b_h$ and absent at their common site, so cost at most $e_{b_h}$. Summing these bounds and using the final size $ms+1-\tau_L$ proves (6). This proof allows arbitrary returns of a name before its last arrival.

For $g=0$ the impossible inequality recovers the shortest path test. For $g=1$ let $h$ be the sole temporary index and $b=b_h$. Then $b\in J$, so $e_b$ cancels and
$$
                   \sum_{j=h+1}^{b-1}e(X_{j-1},U_j-i_h)\ge1.     \tag{7}
$$
Thus any equality comparison systems covering only these particular transverse edges suffice. More generally, the $b_h$ are distinct, so every departure term in (6) cancels except when the departure step itself starts a temporary run. The remaining positive terms can be used in the packing inequality (5).

For $g=1$ and $h>0$ the transverse entries $Z_j=U_j-i_h$ in (7) lie consecutively on a shortened path
$$
    X_0,\ldots,X_{h-1}, Z_{h+1},\ldots,Z_{b-1}, X_b,\ldots,X_L.
$$
It has length $m-1$ and is therefore a geodesic. Indeed $Z_{h+1}$ inserts $y_{h+1}$ in place of $x_h$, successive $Z$ entries exchange $x_j$ for $y_{j+1}$, and the last exchange inserts $y_b$ in place of $x_{b-1}$. If the interior is empty, the direct shortcut suffices. The $Z$ entries need not all be high. For $h=0$ the analogous shortened geodesic is $Z_1,\ldots,Z_{b-1},X_b,\ldots,X_L$, starting directly at $X_1$ if $b=1$. Its first entry meets $X_L$ just at $y_1$ since every index from one on is permanent. In both cases (7) controls comparisons between the old path and the shortened one.

## Every time slice, with no departure charges at isolated runs

The preceding bound admits a simultaneous strengthening for arbitrary excess $g$. Keep the temporary intervals $[h,b_h)$ for $h\in I$. For each step $j$ let
$$
     r_j=[j\in I]+[j=b_h\text{ for some }h\in I].
$$
Each $r_j$ is 0, 1 or 2. For every time $0\le t\le L$ one has
$$
  1+\sum_{j:r_j=0}e_j
     \le\sum_{j:r_j=2}e_j+
     \sum_{h\in I}\sum_{h<j<b_h}
                e\big(X_{j-[j\le t]}, U_j-i_h\big).                \tag{8}
$$
Thus one can choose the direction of *every* transverse comparison by a single time threshold. Only steps that both end and begin a temporary run have a positive longitudinal cost.

To prove this, let $A=\{h\in I:h\le t<b_h\}$ and $a=|A|$. The tracked points at time $t$ are distinct. Take the names in
$$
        F_t=P_{X_t}\cap\bigcap_{h\in A} P_{X_t-i_h}.
$$
Subtracting the missing portions inside $P_{X_t}$ gives
$$
               |F_t|\ge (m-a)s+1+(a-1)\tau_t.                    \tag{9}
$$
Assign these names to the following slots.

* If the uninterrupted run of use through time $t$ begins at step $j>0$, assign the name to that arrival.
* Otherwise if it ends before time $L$, assign it to the step $j>t$ of its first departure.
* If it lasts from start to end, assign it to slot zero, tracking the point $p$.

The possible slots are the $t$ arrivals, the $L-t$ departures and slot zero. Mark the arrivals starting a temporary interval, the departures ending one, and slot zero when it starts a temporary interval. This marks $g+a$ slots because precisely the intervals containing $t$ have both ends marked in this list. Thus there are $m-a$ ordinary slots.

At each ordinary arrival charge at most $s-\tau_j-e_j$ and at each ordinary departure at most $s-\tau_{j-1}-e_j$, by taking the difference from the preceding or following palette. At ordinary slot zero charge at most $s-\tau_0$, using the face omitting $p$ as in (6).

For a marked start $h$, the assigned names are absent at the face omitting $i_h$ at time $h$ and remain active through $t$. If $b_h\le t$, charge their first appearance in the moving face as in (6), or charge the departure excess $e_{b_h}$ if they are still missing from that face at the departure. If $b_h>t$, membership in $F_t$ guarantees appearance by time $t$, so just the internal comparisons up to $t$ are needed. A marked departure at $b_h>t$ works in reverse. If $h\le t$, the moving face contains these names at $t$, whereas if $h>t$ a residual charge $e_h$ is possible. These are exactly the internal comparisons and directions of (8).

For a step $j\le t$ the net coefficient of $e_j$ in the upper estimate is the indicator of a temporary departure less that of an ordinary arrival. For $j>t$ it is the indicator of a temporary start less that of an ordinary departure. Either way it is $r_j-1$. Comparing with (9) gives (8) after dropping nonnegative size corrections. When $a=0$, the subtraction of $\tau_t$ in (9) is paid by the ordinary arrival at $t$ if $t>0$, and by ordinary slot zero if $t=0$.

For an isolated temporary interval $[h,b)$ with no others, the right side is the sum of forward charges through the chosen time and backward charges afterward. One can minimize over all $h\le t<b$. In particular a necessary condition is some $j\le j'$ in the interval's interior with positive forward excess at $j$ and positive backward excess at $j'$.

## At excess one all same-color transverse charges can be removed

Suppose the high path has length $m$ and ends meeting at $p$, with sole temporary interval $[h,b)$ and tracked point $i=i_h$. Put $Z_j=U_j-i$ for $h<j<b$. Then each threshold $h\le t<b$ satisfies the stronger bound
$$
  1+\sum_{j\notin [h,b]}e_j
   \ \le\ \sum_{\substack{h<j<b\\ Z_j\text{ low}}}
                          e(X_{j-[j\le t]},Z_j).                  \tag{10}
$$
In particular there exist $h<j\le j'<b$ such that $Z_j,Z_{j'}$ are both low and the forward excess at $j$ and backward excess at $j'$ are positive.

To prove this, at every internal step with $Z_j$ high replace $X_{j-1},X_j$ by $X_{j-1},Z_j,X_j$. The first new step exchanges $i$ for $y_j$ and the second exchanges $x_j$ for $i$. The point $y_j$ enters permanently and $x_j$ was present from the beginning, because no other temporary index existed. Thus $i$'s old interval is split into two, possibly with an interval consisting of a single high entry. This can be done at all the indicated steps simultaneously. The new temporary intervals do not overlap, and no step both ends and starts such an interval. Applying (8) at the original entry $X_t$ removes all the indicated transverse charges. All ordinary steps outside the interval remain ordinary. This proves (10). For the final assertion take the first positive forward position and the last positive backward position. If the former were later than the latter, the threshold after the latter would give zero.

### A reading on the odd graph with one point deleted

Fix a point $i$. On the $k$-sets $K$ avoiding it write
$$
   M_i(K)=P_{K+i}\setminus P_K,\qquad
   \rho_K=|P_K|-(ks+1).
$$
For disjoint $K,T$ on the other $2k+1$ points let $Y=K+i$ and $Z=\overline{T+i}$. Then
$$
\begin{aligned}
 e(Y,Z)&=\rho_K+|M_i(K)\setminus M_i(T)|,\\
 |M_i(K)\mathbin\triangle M_i(T)|
    &=\sigma_{YZ}+[h(K+i)\ne h(T+i)]-\rho_K-\rho_T .             \tag{11}
\end{aligned}
$$
Indeed $P_Y\cap P_{T+i}$ equals $M_i(K)\cap M_i(T)$ by disjointness on $K,T+i$ and $T,K+i$. Subtract this intersection from $|P_Y|$ for the first formula. Sum the two orientations for the second formula using complementary palettes. In particular the distance on the left is the same if the other omitted point is used in place of $i$.

For a term of (10), put $T_j=\overline{Z_j}-i$ and $K_l=X_l-i$ inside the run. Then $K_{j-1},T_j,K_j$ is a two-edge walk of disjoint $k$-sets on $2k+1$ points. All three become high on adjoining $i$. The excesses on its two directed edges toward $T_j$ are exactly the two options in (10). The full transverse test at excess one thus sees only pairs of high entries meeting in one point. It also counts only the part of the difference in (11) lost in the specified direction, in addition to the single site slack.

## Two endpoint points and an extra slot

All of (8) and (10) hold if $X_0\cap X_L=\{p,q\}$, using excess $g=L+2-m$ and the following convention. As before track $p$ from the start, and each point upon entry. A track is temporary if the point disappears, or if it lasts to the end and is the track of $q$. In the latter case set $b_h=L+1$. Thus $m-1$ start indices are permanent, covering the final points other than $q$, and precisely $g$ are temporary. Only actual steps $1\le j\le L$ contribute $e_j$ in the formulas.

To see this, keep $F_t$ and all the slots used for (8), and add the final slot $L+1$ tracking $q$ backwards. A name in use on the entire path must be absent at one of $P_{X_0-p},P_{X_L-q}$ because these sites are disjoint. Assign it to the corresponding endpoint slot. The final slot is marked exactly when some temporary interval ends at $L+1$. It costs at most $s-\tau_L$ if ordinary. If marked, the reverse moving-face proof applies to it just as the forward one applies to slot zero. There are $L+2$ slots, $g+a$ of them marked, still leaving $m-a$ ordinary. All other charges and cancellations in (8) are unchanged.

For $g=1$ the detours of (10) apply verbatim, including if $b=L+1$. Every internal step removes a point present since the start and inserts a permanent point. Hence splitting at any high $Z_j$ creates no overlap of temporary intervals and no step simultaneously starting and ending one. In particular (10) holds at every time inside the sole temporary interval. Either orientation of the endpoint labels $p,q$ may be used.

## The exact circle seen at excess one

A high path of length $m$ whose endpoints meet once gives an odd circle of size $2m-1$ in the following precise sense. Close it by one step to the complement of its start, giving a projective walk of length $m+1$. Every point moves an odd number of times. Exactly one point $i$ moves three times, and all other points move once.

Read every middle vertex by its representative containing $i$ and delete $i$ to get a $k$-set in the remaining $2k+1$ points. A step involving $i$ now gives two disjoint $k$-sets. Any other step gives two $k$-sets meeting in $k-1$ points. Insert their unique common disjoint $k$-set between them. This gives a closed walk of disjointness steps of length $3+2(m-2)=2k+1$.

In fact this is a minimum odd cycle and the sets are consecutive $k$-windows in a cyclic order, read with stride $k$. Every point belongs to at most $k$ vertices of this walk and the total number of incidences forces equality. Hence each point misses both ends of exactly one edge, and each edge omits just one point. These omitted labels determine all vertices by alternation. The usual $k$-windows on a $2k+1$ circle read with stride $k$ have exactly this property, so a relabeling identifies the two descriptions. The same incidence bound $k(2r+1)\le (2k+1)r$ for any odd walk of length $2r+1$ proves minimality.

Let $a_j$ be the high indication of $K_j+i$ in disjointness order. For any division of the circle's edges into single steps and consecutive pairs, a single step costs $[a_j=a_{j+1}]$ and a pair costs $[a_j\ne a_{j+2}]$. Indeed a single step passes between opposite representatives and a pair between like ones. There are an odd number of singles, so the walk lifts to one ending at the complement. In particular the original path gives three singles at total cost one. Conversely any such division with three singles and cost one recovers a high path of length $m$ whose ends meet once, rotating the single color change to the end and choosing the high initial lift.

One single and $k$ pairs always give a geodesic. In ordinary window order these are exactly the walks on $k+1$ successive windows closed by a complementary step. For a block with $c$ changes in its $k$ ordinary steps the cost is $c+[c\text{ even}]$. Thus unless a one-change geodesic already exists, **every** block of $k+1$ successive windows in this circle has at least two changes. Equivalently any two consecutive maximal constant runs have total length at most $k$, with the constant circle excluded. The statement about one single holds for every choice of $i$ and circle, without a high path hypothesis.

## Using the losses to pay for other common names

Here is a way to test several starting lists jointly. It does not require any price hypothesis. For a name $f$ active at a high $X$, call $i\in X$ a missing direction if $f(X-i)=0$, and let $r_X(f)$ count these directions. For a name absent at $X$ set $r_X(f)=0$. Put
$$
 D_X=\int (r_X(f)-1)_+\,df,\qquad
 b_X=1+(m-1)\tau_X+\sum_{i\in X}\rho_{X-i}.
$$
Integration here means summation against the masses of names. Counting the missing faces gives the exact identity
$$
                         |L_X|=b_X+D_X .                            \tag{12}
$$
Indeed $|L_X|-D_X=|P_X|-\sum_i(|P_X|-|P_{X-i}|)$.

For highs $X,T$ meeting precisely in $i,j$, a name in $L_X\cap P_T$ has **both** directions $i,j$ missing at $T$. This follows by disjointness of $X-i$ and $T-j$ and of $X-j$ and $T-i$. More precisely one always has
$$
         P_X\cap P_T\subseteq M_i(X-i)\cup M_j(T-j),              \tag{13}
$$
as well as the reversed choice of $i,j$. If $D(P_X,P_{\bar T})=4s+1$ equality holds in both inclusions with disjoint unions. In fact the left side has size $2s-(\tau_X+\tau_T)/2$ in that case, while the right has size at most $2s-\tau_X-\tau_T$. This forces both caps tight. Thus at equality the missing directions over $i,j$ at $X$ and $T$ total exactly two for every name active at both. Such equality holds whenever the distance-two comparison lies on a cost-three complementary geodesic.

Choose a directed graph on the highs with arcs only between sets meeting in two points. Choose weights $w_X\ge0$. For each $T$ impose the following inequalities for all nonempty $B\subseteq T$,
$$
                 \sum_{X\to T:\ X\cap T\subseteq B} w_X
                           \le (|B|-1)w_T .                        \tag{14}
$$
With unit weights this means precisely that at each target the pairs on its incoming arcs form a forest, counting repetitions. Then
$$
  \sum_X w_X\left|L_X\setminus\bigcup_{X\to T}P_T\right|
                        \ge \sum_X w_X b_X .                      \tag{15}
$$
For each name $f$ active at $T$, apply (14) to its missing directions there. Any arc from an $X$ with $f\in L_X$ has its pair inside this set. The total charge to $T$ is therefore at most $w_T(r_T(f)-1)_+$, also if the set is empty. Integrate and sum over $T$. Subtract this upper bound from (12) summed with weights to obtain (15).

For example, to exclude a saving one may test every positive-weight $X$ by starting a closure argument with the facets of $X$ **and all the complements of its outgoing targets**. If every such start is impossible using common equality comparisons, (15) gives the contradiction even if a common name at each $X$ separately was possible. One can also choose the arcs separately for each surviving pattern, since the bound using (14) was pointwise. In that version the left side of (15) counts the names not charged along their own chosen arcs.

## Each temporary interval needs only its endpoint comparison

The time-slice test has a stronger form that allows rerouting far from the given high path. Keep either of the one- and two-point endpoint conventions above. For $i\in X$ write $N_i(X)=M_i(X-i)$, and put
$$
                  d_i(X,Y)=|N_i(X)\setminus N_i(Y)|
                         \qquad(i\in X\cap Y).
$$
The arguments of $d_i$ are middle sets. It satisfies the directed triangle inequality. For a temporary interval $[h,b)$ tracking $i$, define
$$
 C_{h,t}=
 \begin{cases}
    d_i(X_h,X_{b-1}), & b\le t,\\
    d_i(X_{b-1},X_h), & h>t,\\
    d_i(X_h,X_t)+d_i(X_{b-1},X_t), & h\le t<b .
 \end{cases}
$$
In the two-point convention $X_{b-1}=X_L$ when $b=L+1$. The stronger inequality is
$$
       1+\sum_{r_j=0} e_j\ \le\ \sum_{r_j=2} e_j+
                                        \sum_{h\in I} C_{h,t}.     \tag{16}
$$

Indeed a name assigned to a marked start $h$ is in $N_i(X_h)$. If $b\le t$, it stays present across the departure step. If still in $N_i(X_{b-1})$, it is paid for by the departure excess $e_b$ as before. All others together cost at most $d_i(X_h,X_{b-1})$. If $h\le t<b$, membership in $F_t$ guarantees that it is outside $N_i(X_t)$, giving the first part of the last line. Marked departures are the same argument backwards. All ordinary slots and cancellations are unchanged. No first appearance in the moving face has to be charged separately.

For an adjacent step $X,Y$ sharing $i$, a name counted by $d_i(X,Y)$ either is absent from $P_Y$ or belongs to the moving face $P_{Y-i}$. Thus $d_i(X,Y)$ itself need not be bounded by the old transverse excess. In (16) one only counts assigned names, all present at both endpoints of their segment. One may independently choose either the old first-appearance bound or the new bound for each segment. One may also subdivide a segment, since the assigned names remain active throughout, and make this choice separately on each piece.

### Rerouting through a graph of pairs meeting only at the tracked point

Use the graph on all middle sets containing $i$, with edges between $X,T$ meeting exactly at $i$. Its vertices after deleting $i$ are the odd graph on the $k$-sets of $2k+1$ points. On an oriented edge the first formula in (11) reads
$$
                   d_i(X,T)=e(X,\bar T)-\rho_{X-i}.              \tag{17}
$$
Consequently any walk in this graph gives an upper bound on $d_i$ by summing (17). There is **no** requirement that its internal vertices be on the original high path, or even high. When $X,T$ are both high one can instead bound the directed edge cost by $\sigma_{X,\bar T}$. In particular every connected component using only high vertices and protected comparisons has a single common set $N_i$ up to null mass. A protected comparison here means one known to have zero Hamming slack, for instance by occurrence on a price-three complementary geodesic.

As a result, a high path with endpoints meeting in one or two points and no step simultaneously starting and ending temporary intervals cannot have the following property in a saving. For each temporary interval the two endpoint entries $X_h,X_{b-1}$ belong to the same protected component for its tracked point. Indeed take $t=L$ in (16). This component test imposes **no condition on the intermediate entries** of any temporary run. It includes long excursions with arbitrary overlaps.

More generally apply the weighted comparison bound (4) using one routed walk of high vertices for each required directed distance. For a given threshold include any positive longitudinal terms $r_j=2$ as in (8). All directed costs in (17) are bounded by their oriented excesses, so opposite orientations of a projective edge can still use the larger of the two aggregate loads. One may optimize the routing jointly or split any charge among several routes.

## A transfer between two temporary points costs nothing

In fact **all positive longitudinal terms can be dropped** from (8) and (16). For either endpoint convention and every time $t$ one has
$$
             1+\sum_{j:r_j=0} e_j\ \le\ \sum_{h\in I} C_{h,t},     \tag{18}
$$
and the corresponding version with the transverse sum from (8). One may use the segment choices described after (16).

Keep exactly the assignment of names in (8). Link $h$ to $b_h$ if the departure step $b_h$ itself starts another temporary interval. This partitions the temporary intervals into chains. At a link $j=b_h$ the departing tracked point is $i_h$ and the arriving one is $i_j$. The two moving faces are **the very same site**,
$$
                      X_{j-1}-i_h=X_j-i_j .
$$
For starts on the left of time $t$, follow the assigned names forward as in (16). Those still missing at the departure, when $j\le t$ is a link, can simply be passed to the next interval. They are then active at $X_j$ and absent at $X_j-i_j$. Combine them with the assigned names beginning at $j$, all of which have the same property. These sets of names are disjoint by the original slot assignment. Thus on each interval the indicated distance bounds the whole charge once, including all names passed into it. The same observation applies to first-appearance charges. At an unlinked departure $j\le t$ the remaining names still charge $e_j$, paid by the ordinary arrival at $j$.

For the departures to the right of $t$ run the same procedure backwards. At a link $j>t$ any name still absent at $X_j-i_j$ is active on both sides of the step, so it can be passed to the earlier interval. At the time slice the condition defining $F_t$ ends propagation in either direction. Thus no link incurs a longitudinal charge, while all ordinary slots and all unlinked endpoints have their previous estimates. This proves (18).

Consequently the endpoint-component exclusion following (17) works for **every high path**. There is no restriction on overlaps of temporary intervals or on simultaneous departures and entries.
