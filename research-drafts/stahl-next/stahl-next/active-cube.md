# Four-point traces and a cube of signs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [five-point complement problem](five-outside.md#result),
the two repeated blocks together have **at least nine points**.
Thus the only remaining sizes are $(4,5)$ and $(5,5)$.
The proof also recovers the [seven-point exclusion](five-outside.md#removing-the-singleton-points-together)
without a finite certificate.

Here is a more general obstruction, allowing arbitrarily many names.
Let $U=Y\sqcup J$ with $|J|=3$. Color the five-sets of $U$ so
disjoint sets have different names. Suppose every $|U|-4$ points
see at most $l+2$ names, and fix any $l$ names $L$. Call a four-set
$T\subset Y$ **active** if $Y\setminus T$ sees all of $L$.

Pair ten points of $Y$. A vertex of the five-dimensional cube
chooses one endpoint per pair. An edge $e$ specifies the four
common choices $T_e$ of its endpoints. Give the vertices signs
which are opposite at antipodes. An edge is split if its endpoint
signs differ.

**Some split edge has an inactive four-set.** The same obstruction
works on four pairs if the sign is just a fifth, dummy coordinate.
In that case some choice of four endpoints is inactive.

## Applying the obstruction

Use the [assignment at a pair](five-outside.md#two-repeated-names-at-a-pair)
$P\subset H$, with repeated blocks $A,B$ in $D$, $V=A\cup B$,
$W=D\setminus V$ and $s=|V|$. Take
$$
 Y=D\cup P,\qquad J=H\setminus P,\qquad
 L=C\setminus\{\text{the two repeated names}\}.
$$
Here $l=p-2$. Suppose first that $s=8$. Pair $V\cup P$, including
$P$ and a pair in each repeated block. Every full choice of five
endpoints has one of the two free names. It contains only one
point of $H$, no singleton point and neither block. Use these two
names as signs. Opposite choices are disjoint, so have opposite signs.

Let $e$ be split and $-e$ its opposite edge. The two ends of $-e$
show both free names on $Y\setminus T_e$. For each $w\in W$,
the five-set $T_{-e}+w$ also lies there. Both free names are forbidden
on it by the two ends of $e$. It must have the name assigned to $w$.
Thus $T_e$ is active for every split edge, a contradiction.

For $s=7$, choose four disjoint pairs in $V\cup P$ including
$P$ and one in each block. Write $z$ for the ninth point. Each
choice $T$ of four endpoints has $T+z$ colored by the unique free
name. For the opposite choice $T'$ all $T'+w$ therefore have their
respective singleton names. Together with $T'+z$ these make $T$
active, again impossible.

## Three outside points

Suppose all split edges are active. For an active $T$, write
$p_i(T)$ for the name of $T+i$, $i\in J$. For a triple $R\subset T$
write $q_i(R)$ for the name of $R\cup(J\setminus\{i\})$.
All these names are outside $L$ by disjointness from $Y\setminus T$.

The complement of any four-set $K$ with $K\cap Y$ contained
in an active four-set sees all of $L$, hence at most two other names.
We apply this to the split edges of the cube, writing $p_i(e)$
for $p_i(T_e)$.

1. **Majorities.** Take $K=T_{-e}$. The three $p_i(e)$ use at
   most two names. Write $a(e)$ for their majority. We have
   $a(e)\ne a(-e)$, since the two majorities can be taken at
   different outside points.
2. **Steps in a square.** Suppose $e,f$ are two split edges in
   one square. Their four-sets contain a common triple $R$ of
   fixed choices. The opposite triple $R'$ is disjoint from both
   and lies in $T_{-e},T_{-f}$. Take $K=R'+i$. Outside $L$ at
   most two names occur among
   $$
     p_j(e),p_j(f)\quad(j\ne i),\qquad q_i(R).
   $$
   In particular both majorities occur. If $a(e)\ne a(f)$,
   the opposite majorities cannot be the same two names in reverse
   order. Choose $i$ at which both opposite majorities occur.
   Then $q_i(R)$ avoids both by disjointness, which is impossible.
   Also, if both lists $(p_j(e))$ and $(p_j(f))$ are nonconstant,
   their two-name palettes agree. Choose $i$ deleting a majority
   entry from each list.
3. **Steps in a three-dimensional face.** Its opposite face
   has two common fixed choices $B$. If there is a split edge
   in the face, $B$ lies in an active four-set. For each $i$ take
   $K=B\cup(J\setminus\{i\})$. Thus $p_i(e)$ takes at most two
   values over all split edges in the face. If any list is constant
   with value $a$, every column contains $a$. Two other majority
   values would require at least four places in the three column
   palettes besides $a$. Thus the majorities use at most two names.

   If all lists are nonconstant, their two-name palettes agree even
   for split edges $e,f$ of **different directions** in this face.
   Add to $B$ the endpoint choice opposite to the one fixed by $f$
   in the direction of $e$. This gives a triple inside $T_{-f}$
   disjoint from both $T_e,T_f$. The same deletion of a majority
   entry as in rule 2 proves equality. This connects all split
   edges when at least two directions occur. If only one direction
   occurs, signs are constant in each layer perpendicular to it.
   All four parallel edges are split and connected by square steps.
   In all cases there are at most two majority names on the face.

## Eight facets against nine squares

Work with chains modulo two. Use the complete graph on the names
outside $L$. In its product with itself keep the cells whose two
factors have disjoint vertex sets. A vertex is an ordered pair of
distinct names. An edge moves one of the names along a graph edge,
avoiding the other. A square uses two disjoint graph edges. Swapping
the factors defines an involution $\tau$ fixing no cell.

We send cube faces of dimensions one through four to chains in this
product of dimensions zero through three, commuting with boundary
and sending antipodes to swaps. Send cube vertices to zero.

* Send a split edge $e$ to $(a(e),a(-e))$ and all other edges to
  zero.
* In each square pair up the split edges, which occur in even
  number. For each pair connect the corresponding ordered pairs
  by changing each coordinate that differs once. An order of
  changes avoiding equality exists by the no-swap rule above.
  Use the sum of these paths. Make the choices at opposite squares
  by swapping.
* For a three-dimensional face the paths around its boundary
  form a cycle by the pairing rule. In either factor there are
  at most two names on these paths by rule 3, applied to the face
  and its opposite. Thus the cycle is zero or the boundary of
  a single square. Indeed with a common name between the two pairs,
  at least one corner is forbidden and no cycle remains. Send the
  face to zero or to that square, respectively.
* Send each four-dimensional face to zero. Its eight facets give
  a two-cycle supported on at most eight squares. In a product of
  simple graphs a nonzero two-cycle needs at least **nine** squares.
  Fixing a first-factor edge in any term, the second-factor edges
  paired with it form a nonempty cycle by the boundary condition.
  There are at least three, and each of them similarly needs at
  least three first-factor edges. So the eight facets cancel.

## The parity contradiction

Write $-$ for the antipodal map. Take a cube path $Z_1$ from any
vertex to its antipode. For $i=1,2,3$ choose a cubical chain $Z_{i+1}$
with boundary $Z_i+(-Z_i)$. These are cycles by induction, and the
full cube is contractible. All the faces used have dimension at most
four, so none equals its own opposite.

Let $x_0,x_1,x_2,0$ be the respective images of these four chains.
The path has an odd number of sign changes, so $x_0$ has odd total
coefficient. Yet, writing $N=1+\tau$, we have
$$
 \partial x_1=Nx_0,\qquad \partial x_2=Nx_1,\qquad 0=Nx_2.
$$
In each dimension $\ker N=\operatorname{im}N$, since cells occur in
two-element orbits. Write $x_2=Ny_2$. Then
$x_1+\partial y_2=Ny_1$, and in turn $x_0+\partial y_1=Ny_0$.
Boundaries of edges and paired vertices both have even total
coefficient. This contradicts the parity of $x_0$.

## Paths of inactive edges

Equivalently, draw a cube edge $e$ if either $T_e$ or $T_{-e}$
is inactive. **Some vertex is joined to its antipode.** Otherwise
the components come in distinct opposite pairs, and we can assign
constant signs on components, opposite on paired components. All
split edges would then have both four-sets active.
