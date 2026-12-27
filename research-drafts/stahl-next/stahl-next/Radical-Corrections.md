# Quadratic directions with a large space of linear corrections

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The rank condition

In a binary antipodal coloring of the middle layer, choose a
perfect matching. Write $y$ for a set $A$ of $r\ge1$ directions
and $x$ for the remaining directions. Assume the transversal
color is
$$
                  F(y)+x^\top B y+q(x)
$$
where $F$ is arbitrary and $q$ is quadratic with polar matrix
$V$. Whenever all but at most two $A$ pairs are fixed to
singletons, require quadraticity in the remaining singleton
choices on each pattern of pair counts. For a cubic in point
indicators these hypotheses hold as soon as $A$ includes the
[cubic support](Cubic-Support.md#the-theorem).

**There is a one-change geodesic to a complement whenever**
$$
             \operatorname{rank}[V\ B]-\operatorname{rank}V
                      \ \ge\ r-3.                            \tag{1}
$$

No bound on $r$ is imposed. For example, if the exterior
directions have no mutual quadratic terms and each gives
a quadratic interaction with exactly two $A$ directions,
view those pairs of neighbors as edges on $A$. At most
three components in this graph suffice, since the span of
its edge vectors has dimension $r$ minus the component count.

## Corrections present under every projection

Define $C=B^\top\ker V$ in $\mathbb F_2^A$. Its dimension is
the left side of (1), by expanding the rank of the stacked
map $w\mapsto(Vw,B^\top w)$ first on the kernel of its top
block. Antipodality gives $B\mathbf1=V\mathbf1$ from the
linear terms in $x$, so $C$ lies in the even-weight space
$E$ on $A$.

Choose any reserved direction $a\in A$. Apply the
[projection](Cubic-Support.md#projecting-the-quadratic-directions-onto-any-specified-set).
Assign exterior directions one by one to $j\ne a$ with
which they have a current quadratic interaction, substituting
$x_i=y_j+\delta_i$. At termination the remaining exterior
bits $z$ interact only with $a$. The projected antipodal
color on $A$ is $H(y)=K(y)+p y_a$, where the restricted
transversal color before the last step is $K(y)+G(y_a,z)$
and $p$ is the constant complement difference of $G$.

Varying the constants produces an affine space of projected
colorings modulo constants. Its space of linear corrections
contains **the same $C$** for every sequence of assignments.
Indeed for $w\in\ker V$ the combination with coefficients
$w_i$ of the rows of $B+VP$ in the
[dimension formula](Cubic-Support.md#varying-a-substitution)
is $w^\top B$. The missing coefficient at $a$ is recovered
by evenness. Under failure, no projected coloring in this
affine space admits a one-change path on its ordinary cube.

## Three forced classes

Assume failure. On any ordinary cube path to a complement
for $H$, index the change vector $d$ by the directions in $A$.
Its weight is odd. It cannot be congruent to any unit vector
modulo $C$ since adding a correction in $C$ adds that exact
vector to the changes.

The odd vectors modulo $C$ form an affine space of dimension
at most two by (1). The images of the units span it affinely,
since differences of units span $E$. To miss even one point
requires dimension two and exactly three distinct images of
units. Thus the directions form three nonempty classes according
to these images. The subspace $C$ consists of the vectors of
even weight on **each** class, by containment and dimension.
The change vector always has odd weight on every class. This
is the only missing point. Moreover, varying the substitution
constants can produce **no further linear corrections**. An
additional one would move that missing point to a unit image.

Every projected $H$ splits as a sum of three functions, one
on each class. Indeed interchange two consecutive flips from
different classes in an ordinary path. The parity on each
class is fixed, so the second difference in those two
directions is zero. The flips can be first at an arbitrary
start, giving the assertion everywhere. Each of the three
functions has constant complement difference one.

## Reserving two directions

Take $a,b$ in two different classes. Perform the assignments
with both directions reserved, so each assignment uses a
$j\notin\{a,b\}$. At termination no remaining exterior
variable can interact with $b$. Otherwise make one or more
further assignments to $b$ until none is possible, obtaining
a valid projection with only $a$ reserved. No interactions
with other eligible directions can reappear, since a
substitution onto $b$ changes only the column at $b$ of the
remaining cross matrix. Varying the last assignment adds a
correction with coefficient one at $b$, zero on every other
direction except $a$, hence the vector $e_a+e_b$. This is
outside $C$, impossible.

We have therefore reached an ordinary projection with
$a$ reserved **without having assigned anything to $b$**.
Take $c$ in the third class. Pick any order and starting
bits on $A$, and vary the assignment constants to obtain
changes exactly at $a,b,c$. This is possible since the
correction needed lies in $C$. Keep this choice of constants
and the resulting projected coloring $H$.

In each class rotate its path to put the unique change last,
appending the removed prefix complemented. Before this last
step either orientation of the changing bit can be reached
with every other terminal bit fixed, by reversing and
complementing the monochromatic prefix within the class.
This uses its constant complement difference one. Execute
the three prefixes independently by additivity. In particular
the orientations at $a,b$ are available independently, with
the other choices fixed. The projected color at the four
corners is checkerboard.

With these other choices fixed, take the actual pairs
$a,b$ and all the remaining $z$ together. The held choices
on assigned pairs are fixed independently of the two
orientations, since neither $a$ nor $b$ received assignments.
The complement difference on this block of pairs is zero.
Indeed flipping $a,b$ together preserves $H$, hence changes
$K$ by $p$, and flipping $a$ and all $z$ changes $G$ by $p$.
The two-free-pair hypothesis and the
[matching theorem](Matching-Sections.md#the-theorem)
give a monochromatic geodesic across the block from some
transversal to its complement.

Lift the three prefixes through the square substitutions to
meet this starting transversal. Hold $z$ at its initial
choices during those prefixes. After the crossing flip $c$
and its assigned pairs, holding $z$ at its final choices.
This costs exactly one change since the projected functions
are additive across classes. The crossing uses all its points
once, as do the remaining lifted steps. This proves (1).
