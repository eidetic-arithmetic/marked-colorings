# One orientation for every comparison

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Order-sixteen application](Five-Lift-Parity.md#twelve-directed-entries) · [All pairs allowed](Five-Lift-Marked.md#three-disjoint-sets-of-comparisons) · [The later proof with actual tips](Eleven-All-Weights.md#which-signs-can-reach-a-private-pair)

At the last step of one signed-face proof an error on ordered pairs is symmetric, but its sum over unordered pairs is odd. It is a sum of nonsymmetric matrices, one per comparison of lists. The two readings of each entry give row and column constraints. We solve this linear problem on **any finite set of points**.

* At most two exceptional pairs always force even parity. This removes the last 3,372 finite cases from the [unmarked-column argument](Five-Lift-Parity.md#finite-conclusion).
* With arbitrary exceptional pairs there is an exact test by potentials on graphs. When each connected component has a single edge label, there are just three kinds of obstruction. With a matching of differently labeled edges the criterion reduces to outerplanarity of a graph on the **point labels**.
* These statements concern the linear projection. An odd sum there need not come from a marked coloring or even from compatible higher faces.

## The simultaneous test

Work over $\mathbb F_2$. Let $C$ be the set of points and $I$ a finite set of at least two labels. Write $A_i$ for the points labeled $i$, allowing empty blocks. Each point has exactly one label. Some unordered pairs are exceptional and each has a label. Let $G_i$ be the graph on $C$ of the exceptional pairs labeled $i$. In the application the label of $x$ is $L(xd)$ and the edge label of $yz$ is $L(yz)$. Point and edge labels need not agree.

For $i\ne j$ let $U_{ij}$ consist of binary arrays $b$ on $x\ne y$ satisfying three rules.

1. For $x\notin A_i$ the row at $x$ has even sum on each component of $G_j-x$.
2. For $y\notin A_j$ the column at $y$ has even sum on each component of $G_i-y$.
3. The sum of all entries is even.

These are exactly the spaces in [the twelve-entry calculation](Five-Lift-Parity.md#twelve-directed-entries). In a connected graph the edge vectors span the even subsets, by summing along paths. An isolated vertex forces a zero in the corresponding constrained vector.

Call an array **odd symmetric** if it is symmetric and has odd sum over unordered pairs, using one entry per pair. An orientation $F$ kills $b$ when
$$
 F_{xy}+F_{yx}=1\quad(x\ne y),\qquad
 \langle F,b\rangle=\sum_{x\ne y}F_{xy}b_{xy}=0.
$$
No transitivity is required.

**Theorem 1.** Choose one direction of each comparison. No sum of one element of each chosen $U_{ij}$ is odd symmetric if and only if there is **one orientation** killing every chosen space. This is independent of the chosen directions. The assertion also holds with any subset of the comparisons.

**Proof.** The pairing of any orientation with a symmetric array reads its unordered parity. Conversely fix an order on $C$ and consider the subspace of pairs
$$
 \left((b_{xy}+b_{yx})_{x<y},\,\sum_{x<y}b_{xy}\right)
$$
for $b$ in the sum of the spaces. It avoids $(0,1)$ precisely when the last bit is a linear functional of the first coordinates. Extend that functional to the whole space of first coordinates and add it to the last bit. The coefficients on $b_{xy}$ and $b_{yx}$ differ by one, as required. Transposition takes $U_{ij}$ to $U_{ji}$ and preserves the displayed projection by rule 3. $\square$

Here is a graph version useful even for mixed edge labels. For one comparison make a node $(x,Q)$ for each constrained row and each component $Q$ of $G_j-x$, and a separate node $(P,y)$ for each constrained column and each component $P$ of $G_i-y$. Replace all free ends by one node $*$. Each ordered pair $xy$ is an edge between its two corresponding nodes, allowing loops and parallel edges. Then $U_{ij}$ is the space of binary cycles of even total length. Incidence parity at $*$ follows from all the other parities. A cycle may have multiple components.

Consequently the exact simultaneous equations are
$$
        F_{xy}=\lambda_{ij}+u_{ij}(\mathrm{left}(xy))+
                               u_{ij}(\mathrm{right}(xy)).
        \tag{1}
$$
The node potential and constant may depend on the comparison. Only $F$ must be shared. Indeed the annihilator of the common kernel of the incidence rows and the all-ones row is their row span. This proves both directions, even when the all-ones row is dependent.

## Two exceptional pairs suffice in every dimension

**Corollary 2.** With at most two exceptional edges there is always such an orientation, on arbitrarily many points with arbitrary labels.

**Proof.** Order the points in consecutive label blocks. If the edges meet, put the vertices of their three-point path first inside each block, in the order inherited from the path. With disjoint edges arrange that they do not alternate in the order. An edge internal to a block can have consecutive ends. For two edges each running between blocks, group the blocks by edge when the four blocks are distinct. If a block is shared, put it first and order the two ends there in reverse order of their partners, choosing the partners' order first. Put $F_{xy}=1$ when $x$ comes before $y$.

Take $b\in U_{ij}$ and write $A=A_i,B=A_j$. Suppose $b_{xy}=1$ outside the free rows and free columns, so $x\notin A$ and $y\notin B$. There must be an $i$-edge $e$ on $x$ avoiding $y$ and a $j$-edge $f$ on $y$ avoiding $x$. These use both edges. If they share a vertex $z$, the column and row conditions force $b_{zy}=b_{xz}=1$. Deleting $z$ leaves no edges, forcing $z\in A\cap B$, impossible. If they are disjoint, subtract the rectangle $e\times f$. This is an element of $U_{ij}$ and has pairing zero with $F$ by nonalternation. It clears the whole constrained corner since all its possible entries are in $(e\setminus A)\times(f\setminus B)$ and the constraints make them equal.

Now each constrained column is supported on $A$. Pair its ones within components of $G_i-y$. Two such points are on the same side of $y$ in the order. Indeed, a point of another label is outside the block, and in the same block a point between connected endpoints of the path must separate them. For disjoint edges the same assertion follows from consecutiveness within a block. Thus these columns have pairing zero. The same proof works for the constrained rows supported on $B$. What remains on $A\times B$ has even total and $F$ is constant there. This proves the claim by Theorem 1. $\square$

In [order sixteen](Five-Lift-Parity.md#two-exceptional-pairs-in-the-third-row), each of the other two rows supplies at most one pair, since that pair must be its **entire** set of tips. The odd symmetric error from the signed faces is now impossible directly. The four points of the third row and the number of available lists play no role in this last step.

## Components with one edge label

Suppose here that **all** comparisons are used and each nontrivial connected component $X$ of the exceptional graph has a single edge label $i(X)$. Write $P_X$ for the set of point labels occurring in $X$. A point separates two others in $X$ if its deletion disconnects them.

**Theorem 3.** An odd symmetric sum is possible exactly when at least one of the following occurs.

1. Some $X$ contains three distinct points of $A_{i(X)}$ none of which separates the other two in $X$.
2. Two components $X,Y$ of different edge labels share at least three point labels.
3. There is no tournament $T$ on $I$ satisfying all the equations
   $$
          T_{ac}+T_{ad}+T_{bc}+T_{bd}=0
          \tag{2}
   $$
   for four distinct labels with $a,b\in P_X$ and $c,d\in P_Y$, where $i(X)\ne i(Y)$.

The third obstruction admits a witness without any quantification over tournaments. Select tests (2) in which every unordered cross-pair occurs evenly and an odd number of tests interlace in one fixed linear order. Here interlacing means that the two pairs $\{a,b\}$ and $\{c,d\}$ alternate. This follows by writing $T$ as the fixed order plus a bit on each unordered pair. The right side of each resulting equation is exactly the interlacing bit. Inconsistency is equivalent to a sum of equations with zero left side and right side one.

### The three requirements on points

For this component hypothesis, an orientation $F$ kills all comparison spaces exactly under the following conditions.

* It is constant on each $A_i\times A_j$ with $i\ne j$.
* If $x,x'\in A_i$ are connected in $G_i-y$, then $F_{xy}=F_{x'y}$.
* For any two edges of different labels it has sum zero on their product.

For necessity, the first test uses arbitrary pairs of entries in the free rectangle. The second uses $E_{xy}+E_{x'y}\in U_{ij}$ for any $j\ne i$, with $E$ a single-entry matrix. The last uses the whole two-by-two rectangle. By summing this last relation along paths on both sides we get zero on every rectangle in $X\times Y$ for components of different edge labels, equivalently
$$
                         F_{xy}=\alpha_x+\beta_y
                         \quad(x\in X,\ y\in Y).
                         \tag{3}
$$

For sufficiency, take $b\in U_{ij}$. Its entries outside the free rows and columns can be nonzero only in $X\times Y$ with $i(X)=i$ and $i(Y)=j$. These components are disjoint. In this product each constrained row has even sum over $Y$ and each constrained column has even sum over $X$. Choose a pivot $x_0\in X$ in a free row if one exists, and similarly $y_0\in Y$ in a free column if possible. Clear every entry with $x\ne x_0$, $y\ne y_0$ by subtracting rectangles with opposite corner $(x_0,y_0)$. Each rectangle belongs to $U_{ij}$ and pairs to zero by (3). The remaining entries on the pivot column in constrained nonpivot rows vanish by row parity, and likewise for the pivot row. If both pivots are constrained, the entire product is constrained and the pivot entry also vanishes. Do this for every such product. Now pair the entries of constrained columns within components after deleting the column point, and similarly in constrained rows. The second requirement and its transpose kill those pairs. What remains in the free rectangle has even total and the first requirement applies.

### Passing to point labels

A triple in the first obstruction would have each vertex a source or a sink on that triple by the second requirement, impossible. The first requirement defines a tournament $T$ on the nonempty blocks. Extend it arbitrarily to unused labels. Equation (3) gives (2) on four distinct labels. On three common labels it would give sum zero on the six off-diagonal entries of the three-by-three product, while the tournament gives one. This proves necessity of avoiding all three obstructions.

Conversely take $T$ satisfying (2) with the other two obstructions absent. Prescribe $F$ by $T$ on every pair of different point labels. We must fill in the equal-label pairs.

Within $X$, the points of $S=X\cap A_{i(X)}$ admit a path order. For $|S|\ge 2$ take two of largest graph distance in $S$, measured in $X$. Every third point of $S$ must separate those two, since separation by either endpoint would contradict maximality of the distance. Thus all of $S$ lies on a shortest path between the endpoints. Each internal point of $S$ separates earlier from later points of $S$, or a bypass would join the endpoints after deletion. Orient $S$ by path order. This gives the second requirement for $y\in X$. No other equal-label pairs internal to $X$ are constrained.

Between $X$ and $Y$ of different edge labels solve
$$
            \alpha_a+\beta_b=T_{ab}\qquad
            (a\in P_X,\ b\in P_Y,\ a\ne b).
$$
The bipartite graph of these equations is complete minus a matching. Potentials exist if every cycle sum vanishes, by integrating along a spanning forest. It suffices to check chordless cycles by splitting at chords. A vertex on a chordless cycle can miss at most one opposite vertex, so only lengths four and six occur. The four-cycles use four different labels and give (2). A chordless six-cycle requires three common labels, excluded by hypothesis. Fill the diagonal pairs by the same additive formula, using the complementary orientation in the other direction.

Between any other two components, including singletons, orient equal-label pairs uniformly from one component to the other. All the choices between components are constant on each pair of point labels, so the second requirement holds also for $y$ outside $X$. The three requirements are fulfilled. Theorem 1 completes the proof. $\square$

## A graph on the labels

**Corollary 4.** Suppose the exceptional pairs form a matching with pairwise distinct edge labels. Form a simple graph $D$ on the point labels by projecting the matching to its pairs of labels, dropping loops and identifying parallel edges. There is an odd symmetric sum precisely when $D$ is **not outerplanar**, equivalently when it contains a subdivision of $K_4$ or $K_{2,3}$.

**Proof.** Only (2) is at issue, and its tests are exactly the pairs of vertex-disjoint edges in $D$. An order around a circle with no alternating edges gives a solution by cutting the circle anywhere and using that linear order.

The equation for two disjoint edges telescopes to the equation for the endpoint pairs of any two vertex-disjoint paths. Hence the branch vertices of either subdivision would have to pass all tests on the unsubdivided graph. For $K_4$ the sum of the three tests is one. Each unordered pair appears twice, and one test interlaces in a linear order. For $K_{2,3}$ call the two vertices $a,b$ and the three others $i,j,k$. Adding the tests for $ai,bj$ and $aj,bi$ gives
$$
                  (T_{ai}+T_{ib})+(T_{aj}+T_{jb})=1.
$$
The three bits indexed by $i,j,k$ cannot be pairwise distinct.

For completeness, without either subdivision such a circle order always exists. Concatenate orders for disconnected graphs. At a cut vertex put the orders of the pieces next to one another, each starting at the cut vertex, keeping that vertex just once. Neither operation creates alternation. In a two-connected graph on at least three vertices take a longest cycle. Any outside component has at least two attachments. Consecutive attachments would lengthen the cycle. Nonconsecutive attachments give two cycle arcs and an outside path all of length at least two, a subdivision of $K_{2,3}$. Thus the cycle contains every vertex. Crossing chords give a subdivision of $K_4$, so its order works. Such a circle order is exactly an outerplanar drawing by chords. Conversely a two-connected outerplane block has a simple outer boundary through all its vertices, along which no two edges alternate, and the same concatenations work. $\square$

For example, take twelve points in six disjoint pairs, one for each edge of $K_4$, and give their endpoints the corresponding four vertex labels. Give the pairs six different labels. Even though no point is used twice by the matching, an odd sum survives the simultaneous comparison test. Thus a proof using a larger number of tips must control the **joint** arrangement of their labels or use information discarded by this projection. The example is a linear obstruction only.

## Independent regression

Run `leancap-run python3 -B comparison_orientations.py`. The [solver](comparison_orientations.py) builds (1) directly from connected components and eliminates the private potentials before the shared orientation variables. It imports no routine from either original parity checker.

* The zero-, one- and two-edge counts are 15, 312 and 3,045. The solver finds an orientation in every case.
* For the [marked version](Five-Lift-Marked.md#three-disjoint-sets-of-comparisons) it enumerates the 115,975 partitions of ten positions, giving 5,525 orbits under permutations of the four points. Of these, 3,802 admit an odd sum. For each distinguished label keep three sets of still possible orientations, initially the same, under the common comparisons. Assign each incident comparison to one of the three, intersecting its set with the new constraint. Sort the three masks to forget the group names. All three must become empty for each distinguished label. Exactly 44 orbits pass, with counts $1,13,19,9,2$ by number of labels.
* For every graph on four or five points give each nontrivial component one label. Partition those positions and all the point positions together. Theorem 3 and (1) agree on all 3,744 and 244,791 cases, respectively. The first obstruction occurs 102 and 14,348 times. Larger examples separately test the shared-label obstruction, the two forbidden graphs, subdivisions and single-edge deletions.

The examples and enumerations are regression tests. The proofs above are independent of the finite counts.
