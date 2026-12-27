# A rank-four test by switching two links

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Consider a rank-five saving at $n\ge12$ with $n-9+W$ names, integral nonnegative weights $e$ of mass $W$ and demand $1+e(S)$. Fix two points $a,b$ with equal weight $r\le3$. The following holds for **every** trimming to exact demand.

For every four-set $A$ outside the two points, pair up the palettes of $A+a$ and $A+b$ by any bijection fixing all common names. Each pair is a slot, with choices called red and blue respectively. Omit constant slots from the graph. Join slots over disjoint four-sets by a red edge if their red names agree and by a blue edge if their blue names agree. Keep both edges if necessary.

**Even after deleting any 26 slots, there is a slot from which two odd alternating closed walks start, one beginning with red and the other with blue.** In an alternating closed walk here, successive edges alternate along the written walk, with the last and first edges of the same color. Each of the two walks can be taken of length less than twice the number of remaining nonconstant slots.

This applies to every pair of units and every pair of ordinary points across the [remaining patterns](five.md#theorems). In particular it tests links *at marked points* without erasing their marks separately. A single pair, trimming and pairing with a transversal of size at most 26 for the indicated obstructions would rule out the saving.

## Why arbitrary switching is legitimate

Within a four-set, choices in different slots cannot collide since all common entries are fixed. Across disjoint four-sets, opposite choices cannot collide by disjointness of the original five-sets. This also protects every constant slot. Therefore, after any slot deletions, the remaining demands can be filled by switching exactly when one can choose a color at each remaining graph vertex without choosing both ends of any edge in its edge color.

For each edge of color $i$ from $s$ to $t$ impose the implication $(s,i)\to(t,\bar i)$ and its contrapositive. A solution exists exactly when no two opposite choices of one vertex lie in a common strongly connected component. Necessity follows by propagation. For sufficiency order components topologically and choose the later literal in every pair. An implication from a chosen to an unchosen literal would contradict that order using its contrapositive. Directed paths between opposite choices are precisely the odd walks in the assertion, and simple paths suffice.

If switching succeeded, the rank-four ground would have $m=n-2$ points, residual mass $w=W-2r$ and demand $1+r+e(A)$ apart from the deletions. Its price is
$$
 m-6+2r+w=n-8+W.
$$
The [rank-four distance theorem](distance.md#theorem) allows 26 arbitrary losses at that fold. The available palette is one short. This proves the result.

## A test without choosing the bijections

Write $R_A,B_A$ for the two exclusive lists, of common length $s_A$. Call a name in $R_A$ exposed if it occurs in $R_D$ for some $D$ disjoint from $A$, and define exposure in blue likewise. Let $x_A,y_A$ count the exposures. Then
$$
 \sum_A (x_A+y_A-s_A)_+\ge27.
$$
Indeed match exposed entries to unexposed entries as often as possible, leaving exactly the indicated number of doubly exposed slots. After dropping those slots every remaining vertex has a safe choice.

One may iterate. Whenever a slot has a choice with no edge left, remove it for free, since it can be filled in reverse order. More generally at a four-set one may permanently take any currently unexposed name, discard an arbitrary opposite entry, and restart with the reduced lists. This works because all opposite choices at disjoint four-sets were already protected. Any sequence of such reductions must still leave at least 27 units of unavoidable loss. This argument uses the original palette budget, regardless of how many names remain active.

## Single links and the second distance

At a single point $a$ of weight $r\le3$, make one graph per name. Its vertices are the four-sets whose extensions by $a$ have that name, with disjointness as adjacency. Write $\tau$ for minimum vertex cover size. Then
$$
 \sum_c\tau(G_c)\ge70.
$$
Indeed discard the covers. On $m=n-1$ points the lists now give intersecting classes at base $1+r$ and mass $w=W-r$. The palette is $m-8+w+r$. Apply [two-name descent](four.md#reduction) $r$ times, preserving the upper bound on losses. At intermediate base $1+j$ the palette has $m-8+w-r+2j$ names, exceeding the maximum required list $1+j+w$ by $m-9-r+j$. This is positive for $n\ge13$ or $r\le2$ in the stated range. For $n=12,r=3$ first pad by one unused color, which still leaves the final palette within budget. The result follows from [the two-saving theorem](two-savings.md#theorem) since at most $m-8+w$ names remain.

One can also use a fresh star at each of any $r$ points to repair losses after descent if no padding is needed. In the first-failure range $n\ge16$, the 70-loss conclusion therefore holds even after subtracting one unit of loss per chosen point of each four-set, with repetition allowed. The chosen points may depend on the covers.

These bounds use no center classification. They do not imply that one can find a cheap transversal in the two-link graph. In particular, a single link need not itself be intersecting, and nonempty intersections of the two palettes alone do not supply the required multiplicities.
