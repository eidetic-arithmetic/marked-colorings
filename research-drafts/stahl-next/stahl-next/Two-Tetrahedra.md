# Eight cubic terms on one matching suffice

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Give the $m$-sets of $2m$ points an antipodal binary coloring
of degree at most three over $\mathbb F_2$ in the point
indicators. **If the transversal polynomial of some perfect
matching has at most eight cubic terms, there is a one-change
geodesic to a complement.** There is no restriction on the
quadratic terms or the number of other pairs.

More generally we can use the argument below whenever the
cubic terms on the matching are exactly the two tetrahedron
boundaries on disjoint sets of four directions. A tetrahedron
boundary consists of the four triples in a four-set.

Indeed antipodality makes every pair codegree even by taking
quadratic coefficients in the complement difference. At each
direction in the cubic support its link graph is therefore
nonempty with even degrees, so has at least three edges.
Consequently the number of cubic terms is at least the size
of their union. By [the support theorem](Cubic-Support.md#the-theorem)
we need only treat eight directions in eight terms. Every
link then has exactly three edges and is a triangle. Each
vertex together with the three vertices of its link forms
a tetrahedron boundary, since each of the three link vertices
has a triangle as its own link. None of the four has any
remaining terms. Thus the two boundaries are disjoint.

## A cube calculation

Write $A,B$ for the two sets of four directions. Put
$D(w)=[\,|w|\ne2\,]$ on four bits. This function is the
sum of parity and the indicators of the two constant strings,
so its cubic terms are a tetrahedron boundary.

Consider an antipodal coloring of the ordinary eight-cube
with exactly the stated cubic terms. If no geodesic using
single-bit flips has one change, then after translation of
the bits and ignoring an additive constant its formula is
$$
                       D(A)+D(B)+\sum_{i\in J}y_i,             \tag{1}
$$
where $J$ is an odd subset of **one** of $A,B$. The translation
can be chosen using just the cubic and quadratic coefficients.

Here is the exhaustive proof. Index $A$ by $0,1,2,3$ and $B$
by $4,5,6,7$. The coloring is determined by its restriction
$q$ at bit 7 equal to zero, the other half being read in
opposite colors at complements. As in the
[ordinary path test](Cubic-Support.md#finite-proof-and-replay),
a one-change path exists exactly when $q$ admits a path to a
complement with at most one change. Rotate to put the last
bit last and complement the path if necessary, or append the
last bit in the converse direction.

On this face the difference from $D(A)+D(B)$ is quadratic.
Translations in the first three bits of $A$ can set the
three quadratic coefficients of this difference on these
bits to zero. Flipping one of the three bits adds one to the
coefficient on the other two, and does not affect the other
two coefficients on the three bits. The same holds for
$4,5,6$. These normalizations are independent. Ignore the
constant and enumerate the remaining fifteen quadratic and
seven linear coefficients.

The program [two_tetrahedra.cpp](two_tetrahedra.cpp)
keeps masks of possible current vertices for each flip order
for paths all zero, all one or zero followed by one, using
reversal for the other color order. A mask is transported by
the next flip and intersected with its required color, allowing
an all-zero path to enter the third mask. Test all orders up
to the first success. Exactly sixteen of the $2^{22}$ tests
fail, precisely the stated possibilities. In these cases
the quadratic correction on the face is zero, and the missing
linear coefficient is set by requiring odd total weight.
Replay with

~~~sh
g++ -O2 -std=c++17 two_tetrahedra.cpp -o /tmp/two-tetrahedra
leancap-run /tmp/two-tetrahedra
# 4194304 tests, 16 failures
~~~

## Two usable directions

In (1) call the four-set containing $J$ the odd side and
the other the even side. A marker on the odd side is usable
if it can be the sole change of an ordinary path there.
**Every marker $t$ with $J\ne\{t\}$ is usable.** The following
are all cases up to permutation on four bits numbered $0$ to
$3$. Starting at the indicated subset, flip the three listed
bits in order in one color, then the marker last.

| $J$ | Marker | Start | Three flips |
|---|---:|---|---|
| $\{0\}$ | 1 | $\{2\}$ | $2,3,0$ |
| $\{0,1,2\}$ | 0 | $\varnothing$ | $3,1,2$ |
| $\{0,1,2\}$ | 3 | $\{0\}$ | $1,0,2$ |

Either orientation of the last bit is possible with all other
terminal choices fixed, by reversing and complementing the
three-flip prefix.

On the even side take any marker $s$, name the other three
bits $i,j,k$, start at $\{i\}$, and flip $i,j,s,k$. The color
word is $1,1,1,0,1$. Thus $s$ is the first of two changes.

Apply the [projection](Cubic-Support.md#projecting-the-quadratic-directions-onto-any-specified-set)
onto these eight directions, reserving $a$. Recall that an
exterior bit assigned to an interacting direction $j$ is
identified with it up to a chosen constant. Ordinary projected
flips lift through these identifications with no extra changes.
At termination the restricted coloring is
$$
                        K(y)+G(y_a,z),
$$
where $z$ denotes the remaining exterior bits and $G$ is
quadratic with constant complement difference $p$. The
projected coloring is $H(y)=K(y)+p y_a$.

Suppose $H$ is of type (1) and the markers $s,t$ above are
both untouched by assignments, with $a$ one of them. We
show this suffices. In the projection reach the two pauses
just before the $s,t$ changes, using their monochromatic
prefixes. The orientation at $s$ is prescribed and that at
$t$ is free. On the block of actual pairs $s,t,z$, with the
remaining positions fixed at the pause, the complement
difference is zero. Indeed both $s,t$ change the projected
color individually, so flipping both changes $K$ by $p$,
canceled by complementing the arguments of $G$.

On this block the colors are quadratic on every pattern of
pair counts by the
[coefficient test](Matching-Sections.md#a-cubic-test-and-parallel-classes).
The [matching theorem](Matching-Sections.md#the-theorem)
gives a monochromatic crossing between some complementary
transversals. Use reversal to fit $s$, choose the prefix at
$t$ accordingly and hold $z$ at its required initial choices
while lifting the prefixes. After the crossing make the last
even-side flip $k$ with its assigned bits. This costs one
change. The whole path exchanges every point once.

## Obtaining the markers when the exterior interacts

Assume there is no one-change path. Suppose some quadratic
term joins the support to an exterior variable. Select
$a\in A,b\in B$ so that at least one such interaction has
its support endpoint outside $\{a,b\}$. Make assignments
avoiding $a,b$ as long as possible, then assign to $b$ as
long as possible. This is a valid projection reserving $a$,
since assigning to $b$ only changes interactions with $b$
among the remaining cross terms. At least one assignment
was made.

Vary all assignment constants in this fixed sequence.
The resulting projected colorings all fail on ordinary
paths, so after the common translation in the cube calculation
their $J$ vectors form an affine space of odd vectors, each
supported on one side. It has positive dimension by
[varying the last substitution](Cubic-Support.md#varying-a-substitution).
Moreover each direction $j$ receiving any assignment has
nonconstant coefficient in this space. Change the constant
of the **last assignment onto $j$**. This toggles the
coefficient of $y_j$ immediately, and no later substitution
onto a different direction can affect that toggle. The final
correction at $a$ also misses $j$.

If the affine space meets both sides it consists of just
two vectors. Indeed two distinct vectors supported on one
side and a third on the other would have their sum in the
space, supported on both sides. Choose the coloring with
odd side $B$. In $B$ take $t$ outside $J$, possible by odd
size. Its coefficient is zero throughout the space so it
is untouched, and it is usable. Take $s=a$.

If the affine space stays on one side, all assignments target
that side. In particular $b$ was untouched. Otherwise varying
the last assignment, onto $b$, changes the linear part by
$e_a+e_b$ since the correction is even and that last
exterior bit interacts with no other nonreserved direction.
This contradicts staying on one side. Use the two untouched
markers $a,b$. Choose from the positive-dimensional affine
space a $J$ different from the singleton of the odd marker.
The two-marker argument now contradicts failure in both cases.

## When the exterior has no interactions with the support

Write the transversal coloring as $K(y)+Q(z)$ and $p$ for
the constant complement difference of $Q$. If $p=0$, the
cube calculation gives (1) for $K$. Choose any usable odd
marker, reserve it and take any even marker. No assignments
are needed.

When $p=1$, every $K(y)+y_a$ fails on the ordinary cube,
since any successful projection would lift. The same
translation therefore writes $K$ as $D(A)+D(B)$ plus
an even linear term and a constant. Its linear vector must
be zero. Indeed adding **each** unit to it gives a vector
supported on just one side. If the vector meets both sides,
add a unit on a side while keeping that side nonempty.
If it meets just one, add a unit on the other side. Both
are impossible. Thus the transversal coloring is exactly
the case of [two four-bit colorings and an exterior quadratic](Two-Four-Bit-Blocks.md#statement),
absorbing the constant into $Q$. That theorem gives the
one-change path and finishes the proof.
