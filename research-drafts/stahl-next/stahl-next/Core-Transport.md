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
