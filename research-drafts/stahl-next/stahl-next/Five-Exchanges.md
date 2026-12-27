# Five exchanges and one change on twenty points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

**Every antipodal two-coloring of the ten-sets on twenty points has
a shortest path to a complement with just one color change.**
Each step exchanges one point for another.

More generally, color the $m$-sets on $2m$ points arbitrarily, $m\ge10$.
Let $g(X,Y)$ be the minimum number of color changes along a shortest
Johnson path between $X,Y$. Write $G_j$ for its mean over pairs at
distance $j$ and $p_j$ for the proportion of such pairs with different
colors. With **no antipodality** we have
$$
                          G_5<1.47 .                             \tag{1}
$$
In fact the following inequality holds with $a_i$ given in order
by the five integers $83075266,57791140,80217941,48489225,16695372$
divided by $10^8$:
$$
                G_5\le 0.0002+\sum_{i=1}^5 a_i p_i .              \tag{2}
$$

For the first conclusion take $m=10$. Choose a uniform ten-set $X$
and a uniform $Y$ at distance five. Both $(X,Y)$ and $(Y,X^c)$
are uniform ordered pairs at distance five. Concatenating the two
minimizing paths gives a shortest path from $X$ to $X^c$ with
mean number of changes less than three. Some such path has just
one by antipodality. This gives the
[directed cut](Cut-Paths.md#relation-to-instability-in-consensus)
at rank nine on twenty points, strengthening the earlier
[marked-price result](Loaded-Paths.md#theorem) to arbitrary signs.

The input for the computation is only the integer data and programs
in [five_exchanges.cpp](five_exchanges.cpp) and its include
[four_exchanges.cpp](four_exchanges.cpp). The key reductions are to
count the **same** four-face cost against all the diagonals using
that face, and to measure how the six-point restrictions extend
a common pattern on four points.

## Lower bounds on all ten facets

Take a core of size $m-5$ and five disjoint unordered pairs of
other points. Their transversals together with the core give a
five-cube. On its alternating squares use the
[free diagonal rule](Four-Exchanges.md#two-four-step-inequalities):
sample independently one of the two off-square sets that take both
points of one free pair. Mark its color. A diagonal of the marked
color can be traversed in two exchanges with no color change.
The other diagonal costs two. On a nonalternating square use the
two-edge minimum, zero for equal ends and one otherwise.

For a four-dimensional facet $F$, let $T_F$ sum the eight minimum
costs between opposites in the facet, using orders of its coordinates
in blocks of size one or two, with those square costs. If every
square is alternating, restrict the minimum to two blocks of two,
as in [the four-step replay](Four-Exchanges.md#integer-replay).
This still supplies paths for the comparison below. Write $C_F$
for the number of opposite pairs with different colors. For the
whole five-cube let $C$ be the analogous count out of sixteen and
let $T$ sum the **actual** $g(X,Y)$ over the sixteen opposite pairs.
Let $U$ be the corresponding sum of minima using only ordinary
cube edges. Then $C\le T\le U$ and $T\equiv C\bmod 2$.

If $F$ fixes coordinate $i$, let $q_i$ count the differently colored
edges in direction $i$. Then
$$
                        2T_F+q_i\ge T .                           \tag{3}
$$
Indeed each opposite pair has one endpoint in $F$. Starting there
cross $F$ to its opposite and then exchange coordinate $i$.
Each of the eight facet paths is used in both directions, and
every edge in direction $i$ is used once. The paths are shortest
even with the off-square choices because each block only exchanges
points in its own pairs.

Let $v$ be the score on marked three-cubes in the array
`values` divided by $10^8$, indexed by the 27
[marked classes](Four-Exchanges.md#two-local-tests). Define
$$
                V_F=a_4 C_F+\sum_{H\text{ facet of }F} v(H).
$$
For a fixed coloring of $F$, let $b_F(r)$ be the minimum $V_F$
over all markings for which $T_F\ge r$, or $+\infty$ for an empty
minimum. The first finite inequality is
$$
 5t\le 80\epsilon+5a_5 C+
        \sum_{F} b_F\left(\max\left(0,
            \left\lceil\frac{t-q_{i(F)}}2\right\rceil\right)\right),
 \qquad \epsilon=10^{-4},                                      \tag{4}
$$
for every coloring of the five-cube and every $t$ of the parity
of $C$ in $[C,U]$. Here $i(F)$ is the fixed coordinate. Testing
the lower bounds separately avoids enumerating markings of the
whole five-cube. By (3) each summand for $t=T$ is at most the
actual $V_F$.

Choose the core and pairs uniformly and average (4) at $T$, dividing
by 80. The sixteen diagonals sample distance five uniformly, the
facet diagonals sample distance four, and the eighty occurrences
of three-faces sample the same distribution as a uniform core of
size $m-3$ with a uniform matching of six further points. This
gives
$$
                   G_5\le\epsilon+a_5 p_5+a_4 p_4+\mathbb E v.    \tag{5}
$$

## A square on the extensions of four points

Color the triples of six points arbitrarily. Write $c_i$ for the
proportion of different colors at distance $i$ among them.
Let $\bar v$ be the mean score of the marked three-cube obtained
by choosing a uniform matching and sampling the marks as above.

Use a uniform ordering of the six points. Independently reverse
the colors with probability $1/2$, and independently replace the
color of each triple by that of its complementary triple with
probability $1/2$. The latter acts on each matching cube by
flipping all bits and transports each pair of off-square choices
to the corresponding pair. Both operations preserve $\bar v$
and the $c_i$.

In this random labeling, the first four points determine a
four-bit pattern $K$, the colors of the triples obtained by
omitting each point in turn. For a further point $x$, write $L_x$
for the six-bit pattern on triples formed by adjoining $x$ to
a pair of the first four points. Order the pairs by increasing
four-bit masks, starting with the lowest bit of $L_x$.
For each row $(k,w)$ of the array `tests`, divide its 64 entries
by $10^4$ and set
$$
             \psi(x)=\mathbf 1_{K=k}\, w(L_x).
$$
Use $x,y$ for the fifth and sixth points. Define
$$
          Q=\sum_{\rm rows}\mathbb E_{\rm labeling}
                        \big(\psi(x)^2+8\psi(x)\psi(y)\big).
$$
The second finite inequality is
$$
                   \bar v+Q\le\epsilon+\sum_{i=1}^3 a_i c_i .    \tag{6}
$$

To apply it take a uniform core of size $m-3$ and a uniform ordered
six-set outside. Color each triple by its union with the core.
Then **$\mathbb E Q\ge0$**. Indeed when the complementary-triple
operation is used, work instead with the coloring $X\mapsto f(X^c)$
on the full layer and the core of all points outside the original
core and the six-set. This new core also has size $m-3$ and is
uniform with the six-set. Thus with either global coloring, and
with either direction of the color names, fix the core and the
first four points. The two further points are uniform distinct
choices among $m-1\ge9$ remaining points. Their contribution per
row has conditional mean
$$
       \frac19\,\mathbb E\left(\sum_{i=1}^9\psi(x_i)\right)^2
$$
for nine uniform distinct choices. This proves the required sign.
Averaging (6) and using (5) proves (2).

## The numerical bound and replay

It suffices to prove (1) for $m=10$. In larger dimensions take a
uniform core of size $m-10$ and twenty further points and color the
ten-sets by adjoining the core. Opposites in any sampled five-cube
are distance five pairs in the full graph as well. Equivalently,
a uniform distance five pair in the restriction samples that
distance uniformly and a shortest path inside it lifts to a
shortest path.

Use the [Johnson eigenvalue calculation](Loaded-Paths.md#spectrum-of-one-name)
at $m=10$ with **all** levels $j=0,\ldots,10$. The sign need not
be odd, so we keep the even levels as well. The vector of the
$p_i$ is a convex combination of the disagreement vectors $b_i(j)$
given there. For each $j$ one has
$$
                   \sum_{i=1}^5 a_i b_i(j)\le1.469.
$$
The last step of the checker verifies this with integer ceilings.
Together with (2) this gives (1).

Run the [replay](five_exchanges.cpp) from this folder.

~~~sh
g++ -O3 -std=c++17 five_exchanges.cpp -o /tmp/five-exchanges
leancap-run /tmp/five-exchanges
# six points: 690 orbits, least slack 23727876
# four-cubes: 222 sign orbits, 17109811 markings
# five-cubes: 648843 representatives, least slack 799952
# largest level ceiling 146898030, at level 10
~~~

The two slacks use denominators $2880\cdot10^8$ in (6) and
$10^8$ in (4). The level ceilings use $10^8$. Here are details
of the finite reductions.

* For (6) relabel the six points and apply both independent
  reversals. The checker marks each of the resulting colorings as
  seen while summing the square terms. It averages the score over
  the fifteen matchings, with weights for independent fair choices
  on the alternating squares whose two extra triples differ.
* The four-face tables use coordinate permutations, translations
  of the bits and global color reversal. All markings on each
  representative are checked, using the
  [four-cube cost computation](four_exchanges.cpp).
  The minimum at each exact sum of costs is accumulated downwards
  to give $b_F$. An empty minimum is assigned 1000, which suffices
  in (4) since $t\le80$ and all the other summands are nonnegative.
* For (4) send a facet with least canonical coloring to the face
  with last bit zero, in canonical coordinates. The coloring of
  the parallel facet can be minimized further under the stabilizer
  of the first. These two tests leave at least one representative
  of every five-cube. The checker computes $U$ by trying each
  last coordinate separately on each of the sixteen diagonals.
  It checks the full indicated range of $t$ without imposing any
  joint realizability assumption on different facets.
