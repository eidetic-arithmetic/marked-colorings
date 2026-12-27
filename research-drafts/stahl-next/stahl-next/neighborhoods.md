# Local palettes with no bound on the number of colors

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On twelve points with point weights supported at at most two points, the exact price of $1+e(S)$ on five-sets is $4+\sum e_i$, for **all** sizes of these weights. This excludes the entire one- and two-point support cases in the first open single-demand order, including in arbitrary covers with stars.

The following two finite statements are useful independently. Colors may come from an arbitrary set. A Johnson ball consists of one set and all sets obtained by one exchange.

1. For $2\le k\le5$, in any disjointness coloring of the $k$-sets of $2k+1$ points some Johnson ball uses at least three colors.
2. For five-sets of ten points, every disjointness coloring with at most two colors in each Johnson ball admits two six-sets meeting in exactly two points whose five-subsets use the same two colors.

Proof of the theorem from these statements. Suppose $3+\sum e_i$ names suffice. On the unmarked points choose one name per five-set. Every seven unmarked points use at most two chosen names, since the complementary five-set requires $1+\sum e_i$ names. Thus each Johnson ball uses at most two names. Indeed, if it used more, its center and two neighbors would witness three names on at most seven points. With at most one mark this contradicts statement 1 by restricting to eleven unmarked points.

With two marks $x,y$, use statement 2. Write $U$ for the ten unmarked points and $X,Y$ for the two six-sets. Then
$$\{x\}\cup(U\setminus X),\qquad \{y\}\cup(U\setminus Y)$$
are disjoint. Both must avoid the same two names. Their demands sum to $2+\sum e_i$, but at most $1+\sum e_i$ names remain. This contradiction proves the lower bound. Ordinary coloring and full stars attain it.

## Finite proof of the two statements

[neighborhoods.py](neighborhoods.py) uses only sets and branching on individual colors. The Johnson graph is connected by exchanges. Since a disjoint pair exists, some exchange changes color. The two vertices lie inside a $(k+1)$-set whose $k$-subsets form a clique for exchanges, hence use exactly two colors under the ball bound. Fix this ground subset and choose the smaller multiplicity from 1 to $\lfloor(k+1)/2\rfloor$. Permute its points to prescribe which omitted points give which color. In statement 1 the complementary $k$-set needs a third color.

Each domain contains some named colors and possibly one symbol representing **all** unnamed colors. A forced name is removed from disjoint vertices. Once two distinct names are forced inside a ball, intersect every domain there with that pair. Reject three names or an empty domain. In statement 2 also reject equal two-color palettes on two six-sets meeting in two points. Whenever one such palette is fixed and the other already uses one of those colors, remove the second color from the other six-set.

At a fixed point branch on a nonsingleton domain or one containing the unnamed symbol. For a fresh color introduce one new label everywhere the symbol is present, retain the symbol for later choices and fix the chosen vertex to the new label. All previously unnamed choices are equivalent by permutation. Thus the search exhausts arbitrary palettes. The numerical score changes only the branch order. There is no bound on labels. Every recursion fixes another vertex. The two rank-five checks terminate with no assignments after 392 and 307 nodes respectively.

The first statement suggests asking whether the same conclusion holds at all ranks. The two-point argument also illustrates why retaining the intersection of two local palettes can be stronger than counting the colors on each side separately.
