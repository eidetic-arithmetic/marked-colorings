# A cube with one weighted column

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $U=Y\sqcup\{c,d,x\}$. Give each five-set a name and each
one through $x$ a palette of $w+1$ names instead, for an integer
$w\ge0$. Disjoint sets have disjoint palettes. Suppose every set
$B$ of $|U|-4$ points sees at most
$$
                       l+2+w\mathbf1_{x\in B}
$$
names. Fix any $l$ names $L$. Say a four-set $T$ of $Y$ is active
if $Y\setminus T$ sees $L$.

Pair ten points of $Y$. Use the cube whose vertices choose one
endpoint from each pair. Assign signs to the vertices, opposite
at antipodes. For an edge $e$ between different signs, called a
split edge, let $T_e$ be the four common choices.

**Some split edge is inactive**, meaning $T_e$ is inactive.
As before, the last coordinate can be a dummy with the sign given
by that coordinate, in which case some choice on four pairs is
inactive. The result generalizes the [unweighted cube](active-cube.md#result).
The new case requires a different filling of the boundaries of
the three-dimensional faces.

## Two ordinary columns

Suppose all split edges are active. At each such edge make a row
of the two names on $T_e+c,T_e+d$, and write $X_e$ for the
palette on $T_e+x$. All entries are outside $L$. For a set $K$
of two or three endpoint choices contained in some $T_{-g}$ with
$g$ split, the following rules hold for **all rows with $T_e$
disjoint from $K$**.

* For two choices each column has at most two values. Use
  $(Y\setminus K)+c$ or $(Y\setminus K)+d$.
* For three choices the two columns together have at most two
  values. Use $(Y\setminus K)+c+d$.

In both cases the indicated ground already sees $L$. In cube
coordinates this means we can fix two or three choices of $g$,
and take all split edges that either agree or vary in each of
these directions. Use the **opposite** choices for $K$.

For each $e$ choose a name $h(e)$ in the row which occurs in at
least two of its three columns, counting $X_e$ as one column.
Such a name exists by the bound on $(Y\setminus T_{-e})+c+d+x$.
No column of $-e$ contains $h(e)$ by disjointness. In particular
$h(e)\ne h(-e)$.

In a square two split edges $e,f$ **cannot exchange** the two
names $h(e),h(-e)$. Otherwise, writing these as $a,b$ respectively,
we have $h(f)=b$ and $h(-f)=a$. Take the triple $R$ of fixed
choices of the square and the opposite triple $R'$. The three-choice
rule with $K=R'$ shows that the rows are $aa,bb$, since neither
can use the opposite chosen name. The opposite rows are likewise
$bb,aa$. Now $R+c+x$ needs $w+1$ names outside $L$ and different
from both $a,b$ by comparison with the two opposite rows in
column $d$. Yet $(Y\setminus R')+c+x$ sees $L$, both $a,b$ and
this whole palette, a contradiction.

## When three names appear on a face

In a three-dimensional face any two rows use at most two names
between them, except possibly on parallel edges at opposite corners
of the array of four parallel edges. Indeed use the two fixed
choices of the face, and one more choice either common to both
edges or fixed by one in the direction of the other. Even for the
exceptional pair we may use a third choice in their common direction
if there is a split edge of a different direction in the face.

Thus if more than two names occur at all, the split edges have
just one direction $z$. Here we also used that if every row is
constant, the first column alone contains all the names and the
two-choice rule applies. The signs are constant on either layer
perpendicular to $z$, so all four parallel edges split.

Take a nonconstant row. The opposite corner must introduce a
third name. Both intervening rows are constant, since they must
use only the two names of the first row and fit together with the
third name in two names. Their value must also occur in the
opposite corner. Consequently, up to symmetry the four rows are
$$
                  \begin{matrix} ab & aa \\ aa & ta\end{matrix}
                  \qquad (a,b,t\text{ distinct}).
$$
Indeed the common name $a$ must occur in different columns of
the two nonconstant rows by the two-choice rule. In particular
the only possible changes of $h$ within squares are along the
path $b,a,t$.

## Extending the path across a four-dimensional face

If the displayed configuration occurs on one facet of a
four-dimensional face, **all changes of $h$ within squares in
the entire four-dimensional face still lie on the path $b,a,t$.**

Use coordinates $r,z,u,v$ in this face, with the displayed facet
at $r=0$ and its rows $ab,ta$ at $uv=00,11$ respectively.
In the following uses of the two- and three-choice rules always
include the one choice fixed on the entire four-dimensional face.

* At $r=0$ or varying $r$, the two columns belong to
  $\{a,t\}$ and $\{a,b\}$ respectively. Also the first column
  belongs to $\{a,t\}$ if either $u$ or $v$ is 1 or varying,
  and the second to $\{a,b\}$ if either is 0 or varying.
  In each case the two slots are filled by the displayed facet.
* At $uv=00$ both entries are in $\{a,b\}$, using those two
  fixed bits and the displayed $ab$. At $11$ both are in $\{a,t\}$.
  At $01,10$ at least one entry is $a$, since the columns belong
  to $\{a,t\}$ and $\{a,b\}$ and together with $aa$ use at
  most two names.
* On an edge varying $u$ with $v=0$, use fixed bits $v,z$ of
  that edge in the three-choice rule. This includes the displayed
  row $ab$ since its edge varies $z$. Thus both entries are in
  $\{a,b\}$ and the first is $a$. With $v=1$ use $ta$ instead,
  forcing the second entry to be $a$. The same holds with $u,v$
  interchanged.

In particular no row contains both $b,t$. A row $bb$ is possible
only at $r=1,uv=00$ varying $z$, and $tt$ only at $r=1,uv=11$
varying $z$. These do not lie in one square. Any step between
$b$ and $t$ in a square would require those two rows, by the
three-choice rule. This proves the assertion.

## Filling the grids

Use the [chain construction](active-cube.md#eight-facets-against-nine-squares)
in the product of graphs on the names outside $L$, keeping cells
whose two factors have disjoint vertex sets. Send each split edge
to $(h(e),h(-e))$. Pair the split edges in each square and
connect each pair of images by changing each differing coordinate
once. The no-exchange rule permits these paths. Make opposite
choices by swapping factors.

In a three-dimensional face the resulting boundary cycle lies
in the product of two paths of length at most two. Use the paths
of the face and its opposite proved above, or just an edge when
there are at most two names. Any cycle in a full rectangular grid
is the boundary of a unique sum of its squares modulo two. For
instance eliminate the edges on successive outer rows using the
squares adjacent to them. This filling also works in the retained
cells.

Indeed a forbidden vertex has equal names in both positions.
It must lie on the boundary of the grid. The only possible interior
vertex would require two paths of length two with the same middle
name. But every row in the displayed configuration contains that
name, and some row is constant with it. This is impossible at
opposite edges. At a forbidden boundary vertex, no incident
square belongs to the filling. An outer edge there belongs to
just one square and is absent from the cycle, and if a second
square is incident, the shared edge is absent too. This proves
the assertion, including grids with just one row of squares.
Send each three-dimensional face to this filling.

The eight facets of a four-dimensional face now sum to a two-cycle.
If each of their two projections uses at most two names per facet,
the [nine-square bound](active-cube.md#eight-facets-against-nine-squares)
makes the cycle zero. Otherwise one projection throughout the
whole face lies in a path by the extension just proved. The
fillings use only edges of that path in this projection, since
each square in a filling requires its projected edge in some
boundary step. No nonzero two-cycle is possible. Fixing any edge
in the other factor would give a nonempty cycle in the path.

Thus we can again send every four-dimensional face to zero.
The [parity contradiction](active-cube.md#the-parity-contradiction)
is unchanged. For the dummy version all faces with split edges
vary in the dummy direction, and all fixed choices used in the
proof are real.

## Consequence for two marked points

Suppose $n-9+w_x+w_y$ names suffice for demand $1+e(S)$ with
weights on $x,y$ only. Write $m=n-2$, $p=m-8$. Forget $y$.
Every $n-5$ points remaining see at most $p$ names plus $w_x$
if they include $x$, by the demand on their complement. Thus the
theorem applies after designating any two ordinary points $c,d$
as columns, with $l=p-2$.

By the [one-mark theorem](one-mark.md#theorem), some $m-4$
ordinary points $D$ see $p$ names $C$ in any choice of ordinary
names. Among the four outside ordinary points suppose a pair $P$
has a nonempty family of triples of $D$ extending to a name
outside $C$ with empty common intersection. Assign a missing
name to each point $i$ using $(D-i)\cup P$. The
[two-block count](five-outside.md#two-repeated-names-at-a-pair)
works unchanged. With $Y=D\cup P$, the new cube theorem applies
to the two remaining ordinary points and $x$. Thus the
[exclusion of seven and eight](active-cube.md#applying-the-obstruction),
the [matching property at nine](active-paths.md#deleting-a-free-name-at-nine-block-points)
and the [path tests at ten](one-mark.md#edges-and-paths-on-one-block)
all hold at this pair. In particular the two blocks total at least
nine points.
