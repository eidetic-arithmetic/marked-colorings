# An extra color from two columns

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge2$, $s\ge2k-2$. On $s$ points forbid any number of
disjoint blocks of size at least two, provided **any two blocks
together have at least $k+2$ points**. A set is admissible if it
contains no whole block. Add two new points $a,b$.

* Give each admissible $k$-set of the original points one name.
* Give each admissible $(k-1)$-set with $a$, and also with $b$,
  two names. Require nothing on sets containing both $a,b$.
* Disjoint sites have disjoint palettes.

Then at least **$s-2k+5$ names** are needed, one more than the
ordinary Kneser price on the enlarged ground. The proof also
works with no blocks. It uses a chain map commuting with sign
reversal, then compares it with one which can omit any chosen
name by using the second choices in the columns.

### Omitting some traces

One can restrict the second requirement to a collection of
admissible $(k-1)$-sets, leaving the first requirement unchanged.
It suffices that

* each $k$-set containing a block has a retained $(k-1)$-subset,
* there is a linear order in which each block and each omitted
  $(k-1)$-set contains a consecutive pair.

In particular an individual $(k-1)$-set containing two points
of a block may be omitted. A $k$-set containing a block has at
least two admissible deletions, and we can use a consecutive
pair in the omitted set as the prescribed pair in its block.

## The allowed signs

Write $r=k-1$, $h=s-2r+2$, and suppose $h$ names suffice.
Write $A(T),B(T)$ for the two lists over $T$ of size $r$.
For a subset $X$ of the original ground put
$$
 M(X)=\bigcup_{T\subseteq X,\ |T|=r,\ T\ \mathrm{retained}}
           \big(A(T)\cup B(T)\big).
$$
By default retain every admissible $r$-set.

Use the [signed faces and dual cells](rainbow-pairs.md#signed-faces-and-alternating-words)
on $s$ points, over $\mathbb F_2$. A face $\sigma=(X,Y)$ has
disjoint positive and negative sides. Its dual cell has dimension
$d=s-|X|-|Y|$ and boundary the sum of the cells at immediate
enlargements $\rho\gtrdot\sigma$. Call a face active if at least
one of $M(X),M(Y)$ is nonempty. All enlargements are then active.

On active faces we construct $d$-chains $F_\sigma$ in the signed
complex on the $h$ names, commuting with sign reversal $\tau$,
sending vertices to vertices and satisfying
$$
                 \partial F_\sigma=\sum_{\rho\gtrdot\sigma}F_\rho
                 \qquad (d>0).
$$
At $\sigma$ allow **all positive names outside $M(Y)$ and all
negative names outside $M(X)$**. Never use opposite signs of
one name in a simplex. These permissions shrink on enlargement.

If one side contains an admissible $k$-set, label the face by a
name of one such set, signed by its side and making the choices
commute with reversal. Use the image of the subdivided dual cell
under this labeling, dropping degenerate simplices. On a chain of
faces all positive and negative labels come from disjoint sets
across the signs. They also satisfy the permissions at its smallest
face by disjointness from the opposite columns.

## The only possible tight cell

Fill the remaining active cells in order of increasing dimension.
The prescribed boundary is a cycle by cancellation in pairs,
of even augmentation if $d=1$. If $M(X)\ne M(Y)$ the permitted
complex is a cone, so we can fill. At $d=0$ in this case simply
use its apex.

Otherwise $M(X)=M(Y)=M\ne\varnothing$. We have $|M|\ge4$ by
using $A$ on one side and $B$ on the other. Each side has size
at most $k$, since every $k+1$ points contain at most one whole
block, and hence an admissible $k$-set. Thus
$$
                        d\ge s-2k=h-4.
$$
The permitted complex has dimension $h-|M|-1$. The boundary is
zero by dimension unless $|X|=|Y|=k$ and $|M|=4$.

In this last case each of $X,Y$ contains exactly one block.
Choose $x,y$ from those respective blocks so that $X-x,Y-y$
are retained, possible by the first condition. The $d$ remaining
points $i$ give admissible sets
$$
               X-x+i,\qquad Y-y+i.
$$
Indeed $X+i$ and $Y+i$ each have room for only one block.
Likewise $X-x+y$ is admissible. Its name $c$ lies outside $M$
since it misses $Y-y$, whose two lists together exhaust $M$.
To see this exhaustion, all retained $r$-subsets of $Y$ have
the same $A$ list, forced by the complementary $B$ list at
$X-x$, and likewise for $B$. In particular $d=h-4\ge1$.

The boundary map on the signed complex of the $d$ remaining
points has the same image in top homology as the simplicial map
$$
           +i\longmapsto +f(X-x+i),\qquad
           -i\longmapsto -f(Y-y+i),
$$
where $f$ is the name on an admissible $k$-set. Indeed on the
subdivision choose any vertex of each face before using this
map. The vertex choice is homotopic to the identity within faces.
Both labelings together on every chain still give a simplex by
disjointness, so straight lines give the second homotopy.
But $-c$ is missed, by comparison of $Y-y+i$ with $X-x+y$.
Thus the image is zero in reduced top homology of the signed
sphere on the $d$ allowed names. Its top chain is itself zero
since there are no chains in higher dimension. This includes
$d=1$ with the two boundary vertices counted modulo two.
This completes the construction, making all fillings in opposite
pairs.

## Comparing with a fixed choice of columns

Fix a name $c_0$ to avoid. At each active face choose a signed
name $g_\sigma$ other than $c_0$, positive from an $A$ list
on $X$ or negative from a $B$ list on $Y$. There is always a
second choice. These choices need not commute with reversal.
They give chains $G_\sigma$ by the same subdivision construction,
since comparable faces never have opposite labels of one name.

The two maps agree on cycles up to a boundary. Here are the
details since the allowed signs exclude some of the new labels.
Construct $(d+1)$-chains $H_\sigma$ by coning
$$
             F_\sigma+G_\sigma+\sum_{\rho\gtrdot\sigma}H_\rho
$$
to $g_\sigma$, in order of increasing $d$. The displayed chain
is a cycle by induction, with even augmentation in dimension
zero. The cone is legal. No $F$ at this face or any enlargement
uses the opposite of $g_\sigma$, by the permissions. No $g$ at
any enlargement uses it either, by using the two different
columns across signs. These account for all vertices in the
construction. Hence $\partial H_\sigma$ equals the displayed
chain.

## The parity contradiction

Use the order in the second condition, for instance with each
forbidden block consecutive when all admissible traces are retained.
Every alternating face of size at least $2r-1$ is active,
since one side has size at least $r$ and no side contains a
consecutive pair. For $0\le d\le h-1$
sum the $F_\sigma$ over faces of size $s-d$ alternating from
positive, obtaining $x_d$. By the
[alternating word identity](rainbow-pairs.md#signed-faces-and-alternating-words)
$$
                  \partial x_d=(1+\tau)x_{d-1}\quad(d>0).
$$
The count of alternating simplices of $x_d$ starting with either
sign is odd, in any ordering of the names. It starts at one,
and applying the same word identity on the names gives equality
of successive counts modulo two.

Thus $(1+\tau)x_{h-1}$ is nonzero, by counting its simplices
alternating from positive. It is the image of the sum of all
dual cells at alternating faces of size $2r-1$ with either
initial sign. That sum is a cycle by the word identity.
Summing the equations for $\partial H$ shows that its $F$
and $G$ images are equal, as there is no $h$-chain on $h$ names.
But the $G$ image omits $c_0$, so is zero by dimension.
This contradiction proves the bound.
