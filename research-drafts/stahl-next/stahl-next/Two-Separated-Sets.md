# Avoiding one of two separated sets on a Johnson layer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The connected family theorem

Let $I,J$ be disjoint sets of the same odd size $r=2p+1\ge5$.
Take the Johnson graph on $r$-sets $C$ in their union, restricted
to the two middle ranks $|C\cap J|\in\{p,p+1\}$. Write $\bar C$
for the complement. If two sets of vertices $A,B$ have
**Johnson distance at least three** from each other, there is a
nonempty connected family closed under complementation that
misses $A$ or misses $B$.

Neither forbidden set needs to have any symmetry. We will use
this [to separate two types of exceptions](Odd-First.md#the-two-internal-ranks).
The topological principle is that if deleting either forbidden
set and its opposite broke every complementary component, the
two resulting component signs would have a common zero set
that itself splits into two opposite parts.

## A cube with connected sets of diameter two on its cells

Pair the points of each half among themselves, with one remaining
mixed pair. Choosing one point of each pair gives an $r$-cube
in the two ranks. Use the three-dimensional skeleton of the
geometric cube $[-1,1]^r$ with its central involution. Cone each
three-face from its center over its six boundary squares.
We assign to each closed cell a connected set of Johnson vertices
of diameter at most two. The assignments contain those of all
subfaces and respect complementation. Original vertices, edges
and squares use their own corners.

In a three-face keep the $r-3$ fixed points throughout. Call the
three free pairs $P,Q,T$. Choose $P$ so that taking **both**
elements of $P$ and any one of $Q\cup T$ stays in the two ranks.
Here are all the possibilities.

* If the mixed pair is free, choose it for $P$. If $j$ of the
  other pairs lie in $J$, the corner contributions to
  $|C\cap J|$ are $j,j+1$. The new contribution is one plus
  the indicator that the chosen singleton is in $J$, so is
  one of these two values for $j=0,1,2$.
* Otherwise all corners have a common rank. If the free pairs
  lie in the same half, take any for $P$. If two lie in $I$
  and one in $J$, take the $J$ pair at rank $p$ and an $I$
  pair at rank $p+1$. Interchange the halves for the other
  distribution.

Assign to the center the triple $P\cup\{q\}$ for a fixed
$q\in Q$, suppressing the fixed points. For the cone over
a corner with chosen $u\in T$, connect it to the center by
way of $P\cup\{u\}$. Both steps are Johnson edges. For the
cone over any edge or square include the center, the corners
of the base and these connecting vertices for all of them.
All these sets are connected and have diameter at most two.
Two base corners differ in at most two pairs. Any added triple
meets each corner in a point of $P$, and the added triples
share $P$. This gives nested assignments on the whole face.
Use complemented assignments on the opposite face. Only the
unchanged boundary assignments are shared by different
three-faces.

## Two component signs and a third coordinate

Suppose the conclusion fails. In the graph after deleting
$A\cup\bar A$ each component is different from its opposite.
Give opposite components opposite signs and put zero on
$A\cup\bar A$. Call the resulting odd function $f_A$. Make
$f_B$ in the same way.

Read both functions at the assigned vertices of the subdivided
skeleton, including the centers. Extend over the original edges
and squares by linear and bilinear interpolation, then over each
cone by linear interpolation from the center to the base. The
functions are continuous and odd. If a closed cell has a zero
of $f_A$, its assigned connected set meets $A\cup\bar A$.
Otherwise all its vertices would have the same nonzero sign.

Thus any closed cell meeting the common zero set has an
assignment meeting both deleted sets. By the diameter bound,
there are only two mutually exclusive possibilities. It
meets $A$ and $\bar B$, or it meets $\bar A$ and $B$.
A face also meeting the common zero set must have the same
type as the cell by nesting. The common zero set therefore
splits into two disjoint closed parts exchanged by the
involution. Indeed classify a point by any closed cell
containing it, using the common subface to see independence
of that choice. The parts are closed by finiteness.

There is now an odd continuous map to $\mathbb R^3$ avoiding
zero. Use the two interpolated functions and the difference
of the distances to the two closed parts. If both parts
are empty take third coordinate zero.

Finally there is an odd continuous map from $S^3$ into this
skeleton. Regard a point of $S^3$ as the coefficients of a
nonzero real polynomial of degree at most three. Evaluate it
at $r$ distinct real points and divide by the fourth smallest
absolute value of the evaluations, which is positive. Clip
each entry to $[-1,1]$. At most three coordinates are in the
open interval. Composing the two maps contradicts the
Borsuk–Ulam theorem on $S^3$, proving the connected family
theorem.
