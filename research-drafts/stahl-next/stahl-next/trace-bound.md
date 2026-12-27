# Three marks and complementary traces

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

On $2k+2$ points put arbitrary positive masses $e_i$ on three points, with sum $W$. Suppose $W+3$ colors suffice for demand $1+e(S)$. Write $U$ for the $2k-1$ unmarked points. Fix a color $c$. Mark a $(k-1)$-trace $A$ if the unmarked set $U\setminus A$ receives $c$. Keep all memberships, including extras.

**On each $(2k-2)$-subset $X$ of $U$, the complementary pairs with both traces marked can be oriented so their chosen sides intersect pairwise in at least two points** (for $k\ge3$). At rank five this allows at most 17 such pairs. Thus each color occurs on at most 52 of the 70 unmarked sets through any fixed unmarked point, and at most 93 of the 126 unmarked sets overall. These are necessary conditions. The [final section](#exact-price-for-three-marked-points) proves the three-mark price at rank five.

## Why the orientation exists

For each trace $A$ write $P_i(A)$ for the palette at $A$ extended by mark $i$. For any $(k-2)$-set $B$ in $U$, the complement in the color list of the palette at $B$ extended by the two other marks has size at most $e_i+2$. Denote this complement by $K_i(B)$. It contains $P_i(A)$ whenever $A$ misses $B$. It also contains $c$ if $B$ lies in any marked trace. Thus for marked $A$ disjoint from such a $B$,
$$P_i(A)=K_i(B)\setminus\{c\}.$$
Indeed $P_i(A)$ avoids $c$ by disjointness and needs at least $e_i+1$ names.

Consequently a marked trace having a disjoint marked partner has exactly the same three palettes as every marked Johnson neighbor. Take $B$ inside the partner avoiding the neighbor, possible since only one point changed. Conversely two disjoint marked traces cannot have identical palette vectors. Otherwise the three palettes would be pairwise disjoint by using different marks on opposite sides, requiring $W+3$ names while avoiding $c$.

Take both sides of all intact pairs on $X$ and connect Johnson neighbors. Complementation permutes components and fixes none by the preceding argument. Choose one component from each orbit. This chooses exactly one side per pair. Two chosen sides cannot meet in one point since one would be adjacent to the complement of the other. Nor can they be disjoint. This proves the assertion.

## Numerical consequence

Run `python3 trace_bound.py`. It finds 17 by enumerating cliques with the first four-set fixed by symmetry. Each branch takes the next vertex and retains only later neighbors, stopping when even taking all remaining vertices cannot improve the best. The bound for this auxiliary problem is attained by taking at least three of four fixed points. Thus there are at most $35+17$ marked traces on $X$. Sum over nine choices of omitted point and divide by five. The resulting bound applies even if all eligible unmarked sets take the same color whenever available.

The next constraint to retain is global. For each color the same palette equalities hold across different choices of $X$, even through marked neighbors with no marked partner. If the graph joining those forced equalities has a component containing disjoint traces, discard the assignment immediately. Passing the orientation test alone need not supply palettes.


## Minimal six-trace obstruction to local orientation sufficiency

On the nine unmarked points $0,\ldots,8$ consider the following six marked four-traces for a single proposed color:
$$
\begin{aligned}
 A&=\{2,3,6,7\},& B&=\{0,1,4,8\},&
 C&=\{3,6,7,8\},\\
 D&=\{0,1,2,6\},& E&=\{3,4,7,8\},&
 F&=\{0,4,7,8\}.
\end{aligned}
$$
The only disjoint pairs are $(A,B)$ and $(D,E)$, both on the eight-point set omitting 5. Choosing $A$ and $D$ orients those pairs consistently since their intersection has size two. Every other eight-point set has no intact pair. Thus all local orientation tests and their counting consequences pass.

Call a marked trace active when it has at least one disjoint marked partner anywhere in the marked family. There are exactly four active traces, $A,B,D,E$. The Johnson path $A,C,E,F,B$ has consecutive intersections of size three, and each edge has at least one active endpoint. The forced-palette equality above therefore identifies all three palettes along this path. But $A$ and $B$ are disjoint, so their palette vectors cannot coincide. The two inactive connector traces $C,F$ are invisible in the intact-pair orientation test.

This is minimal by number of traces for this exact graph-closure obstruction. In a conflicting connected component, choose a shortest equality path between two disjoint four-traces. Its length is at least four in the Johnson graph. If there are at most five marked traces in total, the path must have length four and use all five vertices. Vertices at positions one and two (counting the initial vertex as zero) are at Johnson distance at most three from each of the five traces, so neither can have a disjoint marked partner. The edge between them cannot be a forced equality, a contradiction.

The test implemented in `trace_bound.py` rejects a family whenever a connected component of the graph of Johnson edges incident to an active vertex contains two disjoint traces. The six-trace regression confirms that the test is strictly stronger than local orientation alone. The test alone is only necessary. The next two sections use compatibility between colors.

## Two colors cannot cover the unmarked sets

At rank five with the same three arbitrary positive masses, **every pair
of names misses some unmarked five-set** in a hypothetical palette of
size $W+3$. This concerns coverage, even if extra memberships are present.

Suppose otherwise. Choose one of the two names $c,d$ on each unmarked
five-set and write $f(A)$ for the choice on $U\setminus A$. Call a triple
$B$ mixed if its four-trace extensions take both values. For each mark
$i$, both names belong to $K_i(B)$, since both occur on sets avoiding
$B$. Whenever $A$ misses $B$, the list $P_i(A)$ lies in $K_i(B)$,
has size at least $e_i+1$, and avoids $f(A)$. As $|K_i(B)|\le e_i+2$,
**all three lists contain the other name**.

Let $H$ consist of the four-traces disjoint from at least one mixed
triple. On $H$, $f$ properly colors the disjointness graph. Indeed, for
disjoint traces with the same value, extend them by different marks.
Their lists share the other name, a contradiction.

How many traces can lie outside $H$? For each such trace its five-point
complement $X$ has no mixed triple. All triples inside $X$ have the same
extension color, since two sharing a pair have a common four-extension
and the Johnson graph is connected. Thus all 45 traces meeting $X$ in
at least three points have that color.

Two distinct such $X,Y$ cannot give the same color. Here is a finite
check using [forced equality](#why-the-orientation-exists). Relabel them
as $01234$ and the consecutive five points starting at $s=1,2,3,4$.
The table gives Johnson paths in the union of their two families.
The endpoints are disjoint. Each edge has an endpoint with a disjoint
partner in the union, so the three palettes agree all along the path.

| $s$ | Path |
|---|---|
| 1 | 0126 → 0123 → 0137 → 0347 → 3457 |
| 2, 3, 4 | 0123 → 0124 → 0145 → 0456 → 4567 |

Hence at most two traces lie outside $H$. In any cyclic ordering of
the nine points, the nine consecutive four-point intervals form an odd
cycle when read in steps of four. In a random ordering the expected
number outside $H$ is at most $18/126<1$. Some cycle therefore lies
entirely in $H$, contradicting its two-coloring.

Run `python3 -B trace_bound.py` to check the four paths and the cycle.
The argument needs a fixed pair covering all unmarked sets. With more
names, $f(A)$ may lie outside the pair at a mixed triple, and the forced
common second name no longer follows.

## Exact price for three marked points

**On twelve points, demand $1+e(S)$ on five-sets costs $4+W$ for
arbitrary nonnegative integral marks supported on at most three points.**
The upper bound uses an ordinary four-coloring and the marked stars.
[Winding](winding.md#marked-consequence) handles smaller supports.

Suppose $W+3$ names suffice with three positive marks. Choose one name
$f(A)$ on each ordinary five-set $U\setminus A$. For each ordinary pair
$p$ let $L(p)$ collect the choices on traces containing $p$. The set
consisting of $p$ and all three marks needs $W+1$ names and avoids
$L(p)$, so $1\le |L(p)|\le2$. Any two lists intersect since their
pairs fit in a four-trace. In fact all six edge lists on any four
points contain the choice on those four points.

**All pair lists have a common name.** Otherwise there is no singleton,
and the lists are exactly the three edges of a triangle of names.
Indeed starting with two distinct lists $ab,ac$, a list missing $a$
must be $bc$, and only these three pairs meet all three. Color ordinary
edges by these three list types. No four points see all three types.
Take adjacent edges $xy,yz$ of different types, possible by connectivity
of the line graph. An edge $uv$ of the third type must miss $x,y,z$.
Then $yu$ cannot have the third type by considering $xyzu$. Either
of the first two types gives all three on $xyuv$ or $yzuv$, impossible.

Write $a$ for a common name. By the [two-color exclusion](#two-colors-cannot-cover-the-unmarked-sets)
there are traces $R,S$ with distinct choices $b,c$ different from $a$.
Every pair in $R$ has list $ab$ and every pair in $S$ has list $ac$.
Hence $|R\cap S|\le1$. Every trace meeting each in at least two points
is forced to choose $a$. Both possibilities contradict
[palette equality](#why-the-orientation-exists), as witnessed below.

| $R$ | $S$ | Johnson path forced to choose $a$ |
|---|---|---|
| 0123 | 3456 | 0145 → 0134 → 0347 → 0367 → 2367 |
| 0123 | 4567 | 0145 → 0146 → 0167 → 0267 → 2367 |

As before, the ends are disjoint and each step has an endpoint with
a disjoint partner among the forced traces. The check in
`python3 -B trace_bound.py` uses only these forced traces. This proves
the price. With four marks the set of all marks plus an ordinary pair
has size six, so the pair-list argument no longer applies directly.
