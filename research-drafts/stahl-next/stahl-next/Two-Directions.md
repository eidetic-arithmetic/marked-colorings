# Two arbitrary directions in an antipodal edge coloring

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Color the edges of a binary cube by red and blue, with antipodal
edges of opposite colors. Distinguish two directions $A,B$ whose
edge colors are unrestricted. Partition all remaining directions
into blocks of size at most four. The color of an edge in a block
may depend arbitrarily on that block and on the bits $a,b$ in
the two distinguished directions.

**There is a monochromatic geodesic to an antipode in each color.**
The number of blocks is unrestricted. In particular a first failure
of the antipodal geodesic assertion must resist this partition for
**every** choice of the two directions.

Consequently in an arbitrary two-edge-coloring with **one**
distinguished direction and blocks as above there is a monochromatic
antipodal geodesic or one-switch geodesics of both starting colors
from the same vertex. Indeed [the extra direction](Affine-Edge-Paths.md#the-exact-obstruction-in-the-next-dimension)
used to prove that dichotomy is just the second unrestricted
direction. The other layer is obtained by complementing, which
preserves the block dependence. This gives a one-change Johnson
geodesic whenever on [emptying one matching pair](Affine-Edge-Paths.md#emptying-one-pair)
all but one of the directions meet the block condition. Thus one can
choose a second pair whose associated sets are colored arbitrarily,
and whose choice of point can affect every other block.

## Implications between the two directions

Write $x$ for a vector on the ordinary directions and $\bar x$ for
its complement. Let $A_b(x)$ assert that the $A$-edge is red at
$(x,a,b)$ and $B_a(x)$ that the $B$-edge is red there. Negation
acts by complementing both the subscript and $x$.

Suppose there is no red antipodal geodesic. To force
$$
                       A_b(x)\ \Longrightarrow\ B_a(y)             \tag{1}
$$
write $C$ for the ordinary directions where $x,y$ differ and
$M$ for the rest. Use the following test.

* In layer $(a,b)$ one can flip $C$ from $x$ with red edges
  then blue edges, allowing either part to be empty.
* In layer $(1-a,b)$ one can flip $M$ from $x$ in red alone.

The first test ends at $y$ and the second at $\bar y$. Reverse
the red part of the first test to arrive at $x$, flip $A$, follow
the second test, then flip $B$ at $\bar y$. Finally follow the
**antipode of the reversed blue part** of the first test. This
is a geodesic to the antipode of the initial point. Its only
possible blue edges are the two distinguished ones. The second
of them is red exactly when $B_a(y)$ is false, proving (1).

Use the contrapositive for implications starting with $B$.
Equivalently interchange the roles of $A,B$ in the test.
Indeed reversing the first path and taking antipodes reverses
the order of the two colors and exchanges their names, preserving
the required order. The second path need only be reversed.

The implications are also an exact criterion if we ask whether
**some** choice of the two unrestricted directions prevents a red
geodesic. Every such geodesic, reversed if necessary, uses $A$
before $B$. Its three remaining pieces give precisely the two
tests above. Thus take one variable for each antipodal pair of
unrestricted edges, one sign per edge, and impose (1) for every
passing test. A choice preventing red geodesics exists exactly
when no strong component contains a literal and its negation, by
the same [implication argument](Two-Free-Points.md#the-implication-graph)
as for the two free points of the marked problem.

## A single sequence for all blocks

Call the following a successful test on a block. Use only its
edge colors in the four layers. Ask for some block vector $x$ and
two chains of passing tests with these indices and endpoints
$$
\begin{aligned}
 A_0(x)&\longrightarrow B_0\longrightarrow A_0\longrightarrow B_1
                   \longrightarrow A_1(\bar x),\\
 A_1(\bar x)&\longrightarrow B_1\longrightarrow A_1\longrightarrow B_0
                   \longrightarrow A_0(x).
\end{aligned}                                                     \tag{2}
$$
Each unlabeled position has a block vector of its own, common
to its two incident tests. No colors for the distinguished edges
are used when performing this test.

If every block passes, juxtapose their chosen vectors at each
position. For each implication the red paths concatenate across
blocks. For the sorted paths first take all red parts and then
all blue parts, which works since the block colors are independent
of the other blocks. Thus (2) holds on the whole cube, including
when there are no ordinary directions. It identifies a literal with
its negation. This proves the theorem once the local test is checked,
and also allows blocks of any size that pass (2).

## Finite proof

The [generator](two_directions.py) searches for failure of (2).
Layer $a+2b$ opposite layer $3-a-2b$ uses the opposite colors on
complemented arguments. Use just two layers of freely chosen edge
colors. Introduce indicators for a red path on a specified direction
set from a specified start, and likewise for a sorted path, always
using every specified direction once. A red path can be reversed.
A sorted path can be reversed and complemented simultaneously.
Both empty paths are true. A red edge followed by a path forces
the corresponding path on the union, for either type. An all-blue
path, detected by a red path at the antipode, forces a sorted path.
These clauses force all actual paths of the two types.

For each pair of vectors impose the two-test implication for
having an arc in (1), identifying it with the contrapositive.
For each chain and potential endpoints force indicators of its
first two and last two arcs through every possible middle vector.
When both halves hold, the first chain forces a tag at $x$ and
the second forces the absence of that same tag. Thus if (2) fails,
actual reachability and tagging just the starts of the first
chain satisfy the clauses.

Require a tag at zero. Indeed if any tag is present translate
that point to zero. If all are absent, flip both distinguished bits,
interchanging the chains, and replace the tag at $x$ by the negation
of the old tag at $\bar x$. Finally permute directions to sort the
colors incident to zero on layer zero. This preserves the tag there.

The [independent checker](square_rup.cpp) verifies ordered reverse
unit propagation to the empty clause, with the following counts
using CaDiCaL 2.1.2.

| Block size | Variables | Clauses | Checked additions |
|---:|---:|---:|---:|
| 1 | 45 | 82 | 62 |
| 2 | 189 | 531 | 154 |
| 3 | 769 | 3,428 | 1,010 |
| 4 | 3,089 | 22,981 | 101,485 |

~~~sh
g++ -O3 -std=c++17 square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B two_directions.py --checker /tmp/square_rup
~~~
