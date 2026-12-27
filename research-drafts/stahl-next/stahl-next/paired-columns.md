# Two columns on a cube in every rank

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Pair $2k+2$ points into $k+1$ pairs for any $k\ge2$, and
distinguish one pair $\{a,b\}$. Keep only the $k$-sets choosing
at most one point per pair. Require disjoint palettes on disjoint
sets. Give the sets through $a$ demand $A$, those through $b$
demand $B$, and all other sets demand one. For all positive
integers $A,B$ the exact price is
$$
                              A+B+2.
$$

The ordinary four-color Kneser coloring and $A-1,B-1$ full
stars attain this. For $k\le5$ the [perfect matching theorem](matching-cube.md#theorem)
also allows arbitrary point weights. Here we prove the bound in
all ranks using just the two sizes of a set at a cube vertex.

## Two levels of the Boolean lattice

Suppose $A+B+1$ names suffice. The sites using neither $a$ nor
$b$ are vertices $v$ of the $k$-cube of choices from the other
pairs. Pick one name $f(v)$ there. Each edge $e$ gives a common
$(k-1)$-set, which with $a,b$ respectively gives two sites with
palettes $A_e,B_e$ of sizes $A,B$. Put
$$
 P_v=\{f(v)\}\cup\bigcup_{e\ni v} A_e,\qquad
 Q_v=\{f(v)\}\cup\bigcup_{e\ni v} B_e .
$$
We have $P_v\cap Q_{-v}=\varnothing$ by disjointness. Thus
$|P_v|\in\{A,A+1\}$. Adjacent vertices $v,u$ share at least $A$
names in $P_v,P_u$. If both are large then $Q_{-v},Q_{-u}$
have size $B$ and share $B$ names, so $P_v=P_u$ by taking
complements. Consequently along every edge the two $P$ sets
are equal or one contains the other with one extra element.

The inclusion graph on these two levels has no simple cycle
of length at most four. It is bipartite, and distinct lower
sets have at most one common upper neighbor. Yet **opposite
images are incomparable**, since $f(v)$ belongs to $P_v$
and $Q_v$, hence misses $P_{-v}$, and vice versa.

## Antipodes in a tree

We show that any map from cube vertices to a graph of girth
at least five, sending edges to edges or points, sends some
antipodes to equal or adjacent vertices. This will finish the
proof.

Lift the map to a tree by the [reduced-word construction](winding.md#the-lift).
Every closed cube walk reduces by commuting consecutive distinct
flips across squares and cancelling backtracks. The image of every
square reduces by stationary steps and backtracks by the girth
assumption. Thus recording the reduced image walk from a fixed
root is independent of the chosen cube path. These walks form
vertices of a tree by deleting the last step, and neighboring
cube vertices lift to equal or adjacent vertices.

Suppose all lifted antipodes have tree distance at least two.
Draw the finite subtree used with straight edges and no
crossings. At $v$ put two tokens at the lifts of $v,-v$ and
move them linearly on each step. They cannot collide, since
the two edges traversed could meet only at a common endpoint
or along the same edge, and at each end of the step their
distance is at least two.

On a square each token traverses at most two distinct edges
of the tree. Its path lies in a closed star of radius one with
center among its four positions. The two centers are different,
since at a visit to a common center the other token would be
within distance one. If the centers are adjacent, neither
token can visit the other center for the same reason. Hence
neither uses the edge joining them. Contract each loop to its
center along the star. In the adjacent case the paths stay on
opposite sides of that edge. At center distance at least two
the two stars of any strictly smaller radius are disjoint.
Thus the direction of the difference vector winds zero times
around every square, and by reduction around every closed walk.

Take a path to the antipode followed by its pointwise antipodal
path. The difference vector changes argument by an odd multiple
of $\pi$ on the first half and by the same amount on the second.
This contradiction proves the assertion.
