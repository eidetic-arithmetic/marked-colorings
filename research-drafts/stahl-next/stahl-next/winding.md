# Two moving sets and the Johnson obstruction in all ranks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Color the $k$-subsets so disjoint sets have different colors. There is no palette bound. For every $k\ge2$ the following hold.

* On $2k+1$ points some three pairwise adjacent vertices of the Johnson graph have three distinct colors.
* On $2k$ points, if no Johnson triangle has three colors, then two $(k+1)$-sets meeting in exactly two points have the same two-color palette on their $k$-subsets.

Here Johnson adjacency means exchanging one point. This strengthens and removes the finite search in [the local palette argument](neighborhoods.md).

## The lift

Every closed Johnson walk reduces to a point by triangle moves and backtracks. Indeed fix a root and use distance $h$, the number of points outside the root. Two adjacent vertices at the same positive height have a common neighbor one level lower. If the exchange is outside the root, replace the exchanged point by a common missing root point. If inside, remove a common outside point and add the missing one of the two exchanged root points. Split all edges at maximum height this way. Each remaining peak can be bypassed in its lower neighborhood, which is connected: choices of an outside point to remove and a missing point to insert form a grid, with each row and column a clique. Use the triangles through the peak and cancel the backtrack. Repeat.

Suppose no triangle is rainbow. The colors lift to vertices of a tree, adjacent Johnson vertices mapping to equal or adjacent tree vertices. Explicitly record the color sequence from the root, erasing stationary steps and immediate reversals by a stack. Triangle moves preserve the reduced word since only two colors occur. The words form a tree by deleting the last letter, and the final letter recovers the color. Use only a finite subtree and draw it with straight edges in the plane without crossings. A leaf can always be added with a sufficiently short edge. Write $p(A)$ for the lifted position.

## Even order

At $A$ place two tokens at $p(A),p(A^c)$. Move them simultaneously by linear interpolation on a Johnson edge. A collision would require traversing the same tree edge in opposite directions. If this happens on $AA'$, the two unions $A\cup A'$ and $A^c\cup(A')^c$ meet exactly in the exchanged pair. Their palettes are the same two colors, since each union gives a Johnson clique. This proves the second alternative.

Otherwise the direction of the difference of the positions has zero winding on every triangle. Indeed each token stays in a single closed tree edge or point. For distinct edges the two segments are disjoint or meet only at a common endpoint. In their parameter square the forbidden pairs therefore form at most a corner, and the loop contracts without collision. For identical edges the tokens maintain strict order, again a convex condition. The same reasoning covers stationary tokens. By the lift argument every closed walk has zero winding. But take any path from $A$ to its complement and then its pointwise complement. The difference vector negates on the second half. Its argument changes by an odd multiple of $\pi$ on the first half and by the same amount on the second. This is a contradiction.

## Odd order

Use the graph of ordered disjoint pairs $(A,B)$ of $k$-sets. A move changes just one set, keeping the other fixed. Its possible positions at fixed partner form a Johnson clique. Thus a move never collides with the stationary partner, and the direction change around any loop at fixed partner is zero.

For clarity, assign to a Johnson walk of first coordinates the following lifted walk. For a step $A\to A'$ use the unique partner outside $A\cup A'$, changing the partner at $A$ first if needed. At the end change to the requested final partner. All walks with those endpoints projecting to that sequence have the same argument change by the fixed-partner observation. In particular the ordered-pair graph is connected.

A Johnson triangle of first coordinates lifts, up to partner changes at the base, to at most six moves. Each token stays on a single tree edge or point. Indeed the first coordinates form a clique. The three intermediate partners are complements of pairwise unions, which are equal or differ by one exchange, so they too form a clique. The same collision-free rectangle argument gives zero winding on the lifted triangle. Backtracks lift with zero winding as well. Hence every closed ordered-pair walk has zero winding by reduction of its first-coordinate walk. A path to the swapped pair followed by the swapped path contradicts this exactly as before.

## Marked consequence

For every $k\ge2$ on $2k+2$ points, the price of $1+e(S)$ with arbitrary nonnegative integral marks supported on at most two points is exactly $4+\sum e_i$. Suppose $3+\sum e_i$ suffice and select one color on each unmarked set. Every $k+2$ unmarked points see at most two colors by their marked complement. Every Johnson triangle lies in such a set. For at most one mark, restrict to $2k+1$ unmarked points and apply the odd theorem. For two marks $x,y$ the even theorem on the unmarked ground $U$ gives the two unions $X,Y$. The disjoint sets $\{x\}\cup(U\setminus X)$ and $\{y\}\cup(U\setminus Y)$ must both avoid the same two colors, leaving one fewer name than their joint demand. The ordinary Kneser coloring and full stars attain equality.
