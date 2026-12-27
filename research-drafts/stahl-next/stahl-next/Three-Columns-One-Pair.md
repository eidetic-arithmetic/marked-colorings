# A fixed pair of ordinary points can be forbidden

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge4$, $m=n-3\ge2k$, and put $p=m-2k+2$.
Give three designated marks arbitrary nonnegative integer
weights of sum $W$. If $p+2+W$ names suffice for demand
$1+e(S)$ on the $k$-sets, then for **each ordinary pair**
$e=\{x,y\}$ every selection of one name on each ordinary
$k$-set not containing $e$ uses at least $p+1$ names.

The whole family of ordinary sites containing a prescribed
pair can thus be omitted in the test for an optimal ordinary
palette. This uses the actual marked comparisons on both
possible deletions from the pair.

## The last two levels of the chain construction

Suppose a selection $f$ uses only a set $C$ of $p$ names,
padding if necessary. Call a site valid if it is ordinary and
does not contain $e$. Let $P(A)$ denote the selected names
on valid sites avoiding the ordinary set $A$.

Order the ordinary points with $x,y$ consecutive. Use the
[signed dual cells](rainbow-pairs.md#images-of-the-dual-cells)
over $\mathbb F_2$, keeping the faces containing an
[alternating subsequence](Alternating-Window.md#keep-only-faces-containing-a-long-alternating-subsequence)
of length $2k-3$. On a face $(A,B)$ the dual dimension is
$d=m-|A|-|B|\le p+1$. We want equivariant chains of dimension
$d$ with boundary the sum at immediate enlargements, beginning
with vertices at $d=0$. The target will be the signed complex
on $C$ and one comparison symbol, of dimension $p$. Thus the
desired chains through $p+1$ are impossible by alternating
parity.

Whenever some side contains a valid site use the ordinary
simplicial image of the subdivided cell. Choose at each vertex
the signed name of a valid site on one side, equivariantly.
Opposite signs on flags come from disjoint sites. In particular
these chains use only $C$.

A side of size $k+1$ always has a valid site, and two disjoint
$k$-sets cannot both contain $e$. Thus the first untreated
faces have $d=p-1$. Up to reversal they have
$$
                |A|=k,\quad e\subseteq A,\quad |B|=k-1 .
$$
The untreated faces at $d=p$ are of three kinds.

* Regular pairs have both sizes $k-1$ and neither side
  contains $e$.
* The first exceptional kind has both sizes $k-1$ and
  one side contains $e$.
* The second exceptional kind has sizes $k,k-2$, and the
  larger side contains $e$.

At $d=p+1$ each face is alternating and has sizes $k-1,k-2$.
Neither side contains $e$ since its points are consecutive.

## A filling that respects both deletions

On one of the untreated faces at $d=p-1$ permit positive
names from $P(B)$ and negative names from
$$
                   P(A-x)\cap P(A-y).
$$
These permissions contain the boundary. We claim a filling
exists in them. When the lists differ cone to a one-sign
name. For a common list of size $N$, the target is a sphere
of dimension $N-1$, so the only possible problem is $N=p-1$.
Here and below a boundary in dimension zero has even
augmentation.

For this case write $I$ for the $p-1$ free points. If the
boundary is nonzero it must be the whole signed sphere on
the common list. As in the
[degree calculation](rainbow-pairs.md#both-sides-full), the
boundary map on the subdivision is homotopic in that sphere
to the map
$$
            +i\longmapsto +f((A-x)+i),\qquad
            -i\longmapsto -f(B+i).
$$
Indeed these sites are valid and lie on the indicated sides
of the enlarged faces. Choosing one signed free point per
face of the subdivision and applying the displayed assignment
is homotopic to applying it before subdivision. All labels
from this map and the original one on a flag lie together
in a simplex since opposite sites are disjoint. The same
argument uses $y$ instead of $x$.

Thus the names on the $(A-x)+i$ exhaust the common list,
as otherwise the all-positive facet is absent and the degree
is zero. Likewise the $(A-y)+i$ exhaust it. But $B+x$ is
valid and disjoint from all the former sites, and $B+y$
is valid and disjoint from all the latter. Both use the
unique remaining name of $C$. That name belongs to both
$P(A-x)$ and $P(A-y)$, a contradiction. This proves the
claim, including $p=2$ by reduced homology in dimension zero.

## The coefficients at dimension $p$

For every face $\sigma$ of dual dimension $p$ let $b_\sigma$
be the coefficient of the whole signed sphere on $C$ in the
sum at immediate enlargements. That sum is a $(p-1)$-cycle,
so it equals $b_\sigma$ times this sphere. If the face
already has a valid site then $b_\sigma=0$ by the boundary
identity there. For a regular pair $(A,B)$ the coefficient
can be one only if
$$
                         P(A)=P(B)=C .
$$
Indeed the boundary uses only positive names off $B$ and
negative names off $A$. In particular at a formerly untreated
enlargement containing the forbidden pair, one of the two
deletions above recovers the original side.

Orient a regular pair with coefficient one by the
[comparison of the two vectors](Three-Units-All-Ranks.md#comparing-columns)
of actual one-mark palettes $V(A),V(B)$. The entries have
sizes $1+w_i$ and avoid $C$. The vectors differ, since
equality forces disjoint entries and needs $W+3$ names outside
$C$. The following consistency will be useful. If all regular
pairs in a collection with coefficient one contain a fixed
subface $(A_0,B_0)$ of two $(k-2)$-sets, then their orientations
agree. Indeed in every such pair the positive vector has entries
$K_i(B_0)\setminus C$, and the negative vector has entries
$K_i(A_0)\setminus C$. The proof of this formula uses only the
chosen valid sites witnessing the $p$ common names.

For any alternating face $\psi$ of dual dimension $p+1$,
the sum of the coefficients $b_\sigma$ on its immediate
enlargements is even by two-step cancellation. At most one
immediate enlargement is exceptional. Indeed neither side
contains $e$, and one can complete it on a side only when
one endpoint is there and the other free.

Now fix an exceptional face $\sigma$ of coefficient one
incident with at least one such $\psi$. Every such $\psi$
is incident with a regular pair of coefficient one by evenness.
**All** the regular pairs of coefficient one obtained this
way agree in orientation. To see this write the side containing
$e$ first. For the first exceptional kind, every $\psi$ comes
from deleting one endpoint of $e$ and keeps the second side
fixed at size $k-1$. Hence the regular pairs all keep that
same side. Its fixed vector and any $(k-2)$-subset of that
side determine both vectors. For the second kind, deleting
either endpoint leaves a common subface
$(A\setminus e,B)$ of sizes $k-2,k-2$, so the preceding
consistency applies. Give $\sigma$ this common orientation.
Exceptional faces not incident with a final face can be
oriented arbitrarily in opposite pairs.

At each untreated face in dimension $p$ with coefficient one
cone the boundary to the indicated sign of the comparison
symbol. Use zero when the coefficient is zero. The faces
already treated in this dimension also have zero chains by
dimension. At every final face all nonzero terms agree in
orientation and occur an even number of times, so their sum
is zero. Assign zero there. This completes the impossible
chain construction and proves the theorem.
