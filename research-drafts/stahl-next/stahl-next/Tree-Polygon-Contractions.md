# Contracting each calibrated polygon

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The polygons](Tree-Opening-Polygons.md#a-cycle-of-windows) ·
[The filling cells](Tree-Opening-Polygons.md#a-filling-by-two-moving-steps) ·
[The original shortest odd cycles](Tree-Polygons.md#the-boundary-identity)

## The individual obstruction

Use odd $b\ge3$, $r\ge1$, $N=rb+2$, $d=(N-r)/2$. Use the
[slots and separators](Tree-Opening-Polygons.md#omitted-points-and-direct-steps)
on $d$-sets of $N$ points. Give the $b$ slots fixed indices
around the circle. Make a complex of the slides and the squares
and triangles of the
[two moving steps](Tree-Opening-Polygons.md#a-filling-by-two-moving-steps).
At a collision keep the actual ordered visits after deleting
the intermediate visit of zero duration. In particular two
sides displaying the same indexed visits with the same moving
step are identified.

Call a slide **minimal** when there is just one direct step,
the $b$ separators have disjoint omitted $r$-sets and the
endpoints of the direct step are the two remaining points.
Every arc of each window polygon is such a slide.

**Every loop of minimal slides with indexed slots is
null-homotopic in this complex.** After identifying rotations
of the slots, the $b$-fold traversal of each window polygon
is null-homotopic. Consequently a real score on arcs with
zero sum on the specified squares and triangles has zero
circulation on **each individual polygon**. This holds also
for scores modulo two since $b$ is odd.

This rules out the winding tests using only those cells in
[the one-point version](Tree-Polygons.md#a-winding-test-for-the-one-change-problem)
and [the two-point version](Tree-Opening-Polygons.md#a-consequence-for-tests-on-colors).
In the latter the contractions take place on actual calibrated
equal faces modulo time translation, by
[the lift of every filling cell](Tree-Opening-Polygons.md#the-equal-face-interpretation-when-two-points-are-omitted).
The obstruction is stronger than cancellation in the uniform
sum. Restricting the orders in that sum cannot help with these
tests.

## Moving once around the circle

Use concatenation of paths in reading order, working up to
homotopy relative to endpoints. A configuration $P$ is an
indexed list of disjoint omitted $r$-sets $P_i$ at the $b$
separators. The two remaining points are free.

At a collision of the direct step with separator $i$, the
two slots across it have one common point $x$. The points
outside their union, together with $x$, form the set
$$
                     T_i=[N]\setminus\bigcup_{j\ne i}P_j .
$$
The vertex is specified by $i$, all $P_j$ with $j\ne i$,
and $x\in T_i$. Indeed any omission elsewhere prescribes two
absences there, and the point alternates at all other separators.
Points of $T_i$ alternate except at $i$, where $x$ occurs
twice and the rest twice miss. Conversely the exceptional
separator, the other omissions and $x$ can all be read off
from the vertex.

Fix $i$ and all the other omissions. For distinct $x,y\in T_i$
make $x,y$ free. Slide the direct step clockwise through $b$
whole slots starting just after $i$. Its initial chronological
exchange is $x\to y$. At every intervening separator both
points toggle, so the exchange reverses when passing through
it. After $b-1$ such reversals it is again $x\to y$. The
initial vertex in the above description has distinguished
point $y$ and the final vertex has $x$. Call this path $M_{yx}$.

For every third point $q\in T_i$ one has
$$
                           M_{yx}=M_{yq}M_{qx}.                   \tag{1}
$$
To see this, omit $q$ at $i$ and use the two direct steps
$x\to q$ and $q\to y$ initially in the slot after $i$.
Move their positions $t,u$ over the triangle
$0\le t\le u\le b$, measuring time in slots. Crossing any
interior integer commutes a step through a separator omitting
neither endpoint, reversing that exchange. The unit subdivision
of the triangle consists of precisely the allowed squares
and triangles. Its diagonal gives $M_{yx}$. At $t=0$ the
first step collides with separator $i$, replacing the omission
$q$ by $x$. At $u=b$ the second collides with $i$, replacing
$q$ by $y$. These sides give the two paths on the right.

Using (1) twice gives $M_{yq}M_{qy}=1$. Choose a base vertex
for each $i$ and fixed tuple of other omissions, by choosing
any one distinguished point in $T_i$. Use $M$ to join that
base to every vertex with these data, using a constant path
for the base itself. By (1) every $M$ becomes trivial after
transporting its ends to their bases.

## Forgetting the orientation of a direct step

Transport every minimal slide to the bases at its ends,
by prepending the chosen path from its initial base and
appending the inverse chosen path at its final vertex.
For a fixed configuration $P$ a full run through $b$ slots
now has trivial product from any separator. This holds for
either initial exchange on the free pair. Comparing the
products on two successive runs of length $b$ in an ongoing
sequence shows that the first and the $(b+1)$st transported
slides agree. Since $b$ is odd these use the two opposite
exchanges in the same slot. Thus the transported slide depends
only on $P$ and its slot.

Write $L_{ij}(P)$ for the resulting path from the base at
separator $i$ to that at $j$, sliding clockwise. It satisfies
$$
                 L_{ij}L_{jh}=L_{ih},\qquad L_{ii}=1,            \tag{2}
$$
at fixed $P$, since whole runs are trivial. The base at $i$
is unchanged by a change of $P_i$ alone, as $T_i$ depends
only on the other omissions.

## Sharing a side between different triangles

Take distinct separators $i,j$. Make two independent changes
of $P$, exchanging $q\in P_i$ with free $x$ and $y\in P_j$
with the other free point $z$. Write $P^i,P^j,P^{ij}$ for
the three modified configurations. We claim
$$
  L_{ij}(P)L_{ij}(P^j)^{-1} =
  L_{ij}(P^i)L_{ij}(P^{ij})^{-1}.                                \tag{3}
$$
This is equality of the two transports between the bases at
$i$ for $P$ and $P^j$. It suffices to treat odd clockwise
distance $a$ from $i$ to $j$. The other distance is odd
otherwise, and interchanging the roles in (3) gives the
equivalent identity by (2).

Use the triangle of (1) with steps $x\to q$, $q\to z$ and
cut at $i$. Use just the part $0\le t\le u\le a$.
On its side $u=a$ the second step lies immediately before
$j$. That exchange is still $q\to z$, since it has passed
$a-1$ separators. At its collision with $j$ the point $q$
is present on both sides, while both $y,z$ are absent on
both sides. The entire side therefore agrees with the
corresponding side for $P^j$, using $q\to y$ in the second
step. The two points $y,z$ have identical readings outside
the deleted intermediate visit. All other readings and the
moving step agree. This applies also at the two ends by
continuity.

From $t=0$ to $t=a$, the transported path along that side
is
$$
                        L_{ij}(P^i)^{-1} L_{ij}(P).
$$
Indeed it may go back on $t=0$, where $q$ has been replaced
by $x$ in the omissions at $i$, and forward on the diagonal.
Equating this expression with the one for $P^j$ proves (3).
This argument uses the actual labels on a shared side. Merely
adding the boundaries of separate large triangles loses
that information.

## Integrating over the omitted sets

Fix a reference separator $o$ and put $H_i(P)=L_{oi}(P)$.
For two configurations differing only at $i$, define the
path between their reference bases by
$$
                        D(P,P')=H_i(P)H_i(P')^{-1}.
$$
For any three configurations varying only the same $P_i$,
these transports compose. They also have trivial product
around every square of independent changes as in (3).
Indeed on the square $P,P^i,P^{ij},P^j,P$ the middle factors
reduce by (2) to
$$
 L_{ij}(P^i)L_{ij}(P^{ij})^{-1} L_{ij}(P^j)L_{ij}(P)^{-1},
$$
up to conjugation, and this is trivial by (3).

Here is the needed elementary fact about two free points.
An injective word of length $t$ on $t+2$ symbols can move
by replacing one letter by either unused symbol. Suppose
paths are assigned to the moves, respecting reversal. If
their product is trivial on triangles changing one position
and squares changing two positions independently, then it
is trivial on every loop.

To prove the fact, induct on $t$, with the empty word
immediate. For each fixed last letter the assertion holds
by induction. Choose paths from a base in each such class
to the words of the class. By the induction hypothesis all
moves within one class become trivial after transport to
these bases. Between classes with last letters $x,y$, the
possible prefixes avoiding both are injective words of
length $t-1$ on $t$ symbols. They form a connected graph.
Indeed one unused symbol allows any two letters to be
swapped in three moves, and also allows changing the unused
symbol. The squares show that the transported moves from
$x$ to $y$ are therefore all equal. For any three distinct
last letters there is a common prefix avoiding all three.
Its triangle gives the composition law between these class
bases, proving the fact.

Apply the fact by ordering the $r$ entries of each $P_i$
temporarily and concatenating the blocks into an injective
word of length $rb$. A square changing two entries of the
same block already has trivial product by composition in
that block. All other squares are covered by (3). Returning
to an unordered configuration may permute its entries
within blocks. These permutations can be undone with an
unused symbol inside one block at a time. Such corrections
have trivial product since they change only that block
and end with its original set. Thus the transport $D$ is
independent of route on configurations.

Choose paths $K(P)$ from one reference base to all the
others by this transport. Now $K(P)H_i(P)$ is independent
of $P_i$, since a change at $i$ uses $D(P,P')$. These paths
therefore assign a single path to every base in the first
part of the proof. By (2) the transported slide from $i$
to $j$ equals
$$
                      (K(P)H_i(P))^{-1}K(P)H_j(P).
$$
The product telescopes on every loop. Restoring the paths
to distinguished points also telescopes, as required.

Finally every window polygon can be followed with indexed
slots. Its end differs from its beginning by a rotation, so
$b$ successive traversals, carrying the indices along, close
in the indexed complex. Projecting their contraction gives
the unindexed conclusion.
