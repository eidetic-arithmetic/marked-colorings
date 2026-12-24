# Three marks and complementary traces

On $2k+2$ points put arbitrary positive masses $e_i$ on three points, with sum $W$. Suppose $W+3$ colors suffice for demand $1+e(S)$. Write $U$ for the $2k-1$ unmarked points. Fix a color $c$. Mark a $(k-1)$-trace $A$ if the unmarked set $U\setminus A$ receives $c$. Keep all memberships, including extras.

**On each $(2k-2)$-subset $X$ of $U$, the complementary pairs with both traces marked can be oriented so their chosen sides intersect pairwise in at least two points** (for $k\ge3$). At rank five this allows at most 17 such pairs. Thus each color occurs on at most 52 of the 70 unmarked sets through any fixed unmarked point, and at most 93 of the 126 unmarked sets overall. These are necessary conditions. The three-mark price remains open.

## Why the orientation exists

For each trace $A$ write $P_i(A)$ for the palette at $A$ extended by mark $i$. For any $(k-2)$-set $B$ in $U$, the complement in the color list of the palette at $B$ extended by the two other marks has size at most $e_i+2$. Denote this complement by $K_i(B)$. It contains $P_i(A)$ whenever $A$ misses $B$. It also contains $c$ if $B$ lies in any marked trace. Thus for marked $A$ disjoint from such a $B$,
$$P_i(A)=K_i(B)\setminus\{c\}.$$
Indeed $P_i(A)$ avoids $c$ by disjointness and needs at least $e_i+1$ names.

Consequently a marked trace having a disjoint marked partner has exactly the same three palettes as every marked Johnson neighbor. Take $B$ inside the partner avoiding the neighbor, possible since only one point changed. Conversely two disjoint marked traces cannot have identical palette vectors. Otherwise the three palettes would be pairwise disjoint by using different marks on opposite sides, requiring $W+3$ names while avoiding $c$.

Take both sides of all intact pairs on $X$ and connect Johnson neighbors. Complementation permutes components and fixes none by the preceding argument. Choose one component from each orbit. This chooses exactly one side per pair. Two chosen sides cannot meet in one point since one would be adjacent to the complement of the other. Nor can they be disjoint. This proves the assertion.

## Numerical consequence

Run `python3 trace_bound.py`. It finds 17 by enumerating cliques with the first four-set fixed by symmetry. Each branch takes the next vertex and retains only later neighbors, stopping when even taking all remaining vertices cannot improve the best. The bound for this auxiliary problem is attained by taking at least three of four fixed points. Thus there are at most $35+17$ marked traces on $X$. Sum over nine choices of omitted point and divide by five. The resulting bound applies even if all eligible unmarked sets take the same color whenever available.

The next constraint to retain is global. For each color the same palette equalities hold across different choices of $X$, even through marked neighbors with no marked partner. If the graph joining those forced equalities has a component containing disjoint traces, discard the assignment immediately. Passing the orientation test alone need not supply palettes.
