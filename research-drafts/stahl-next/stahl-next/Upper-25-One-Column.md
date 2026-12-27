# A single marked column with disjoint forbidden blocks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $n\ge13$ points. Set aside a mark $v$ and take pairwise
disjoint blocks on the $N=n-1$ ordinary points. Free points are
allowed. Each block is of one of the following types.

* Ordinary blocks have size four.
* Marked traces have size three.

One block in total may be one point smaller. The forbidden sets
are the ordinary blocks themselves and the marked traces extended
by $v$. Give each five-set demand one plus the indicator of $v$,
decreasing it by one on sites containing a forbidden set. No site
contains two such sets.
Sites of demand zero can be omitted. With disjoint palettes on
disjoint sites, at least **$n-7$ names** are required.

Suppose $b=n-8=N-7$ suffice. Trim to the demand. Write $f(S)$
for the name on an ordinary allowed site. Let $P(A)$ be the set of
such names seen on ordinary sites disjoint from $A$. Call an ordinary
four-set $T$ good if $v+T$ has demand two. Then
$$
          |P(T)|\le b-2\quad\text{if good},\qquad
          |P(T)|\le b-1\quad\text{always}.                    \tag{1}
$$
An ordinary set without an allowed site has size at most five.
Indeed six points can contain at most one ordinary block and deleting
a point of that block gives an allowed site. A five-set without
an allowed site contains one ordinary block. Deleting a point of that
block leaves a good four-set, as is seen from the block sizes.

## A forbidden rainbow

Let $A,B$ be disjoint ordinary five-sets containing ordinary
blocks $Q,R$ respectively. We may assume $|R|=4$ by exchanging
them. Write $E$ for the $N-10$ other ordinary points. It is
impossible to have distinct names $c_t$ for $t\in E$ satisfying
$$
         f(A-x+t)=f(B-y+t)=c_t
             \qquad(x\in Q,\ y\in R,\ t\in E).                \tag{2}
$$
Indeed write $W$ for the remaining three names. Each $B-y+x$
uses a name of $W$ by comparison with all $A-x+t$. At fixed
$x$, this name $\alpha_x$ is independent of $y$. The two
names at $v+(A-x)$ exclude every other possibility. Likewise
$A-x+y$ uses $\beta_y$ and $\alpha_x\ne\beta_y$ by disjointness.

For distinct $x,x'\in Q$ the site $v+(A-x-x'+y)$ needs two
names. It misses all $B-y+t$ as well as $B-y+x$ and $B-y+x'$.
Hence $\alpha_x=\alpha_{x'}$ and it uses both other names in $W$.
Similarly the $\beta_y$ are constant. Thus the third name $\gamma$
belongs to all these column sites and their analogues on the other
side.

Write $B=R+j$ and $I=A\setminus Q$. Choose a cycle on the $n$
points with $j$ adjacent to every point of $I$, the blocks $Q,R$
as paths and an internal edge in every other block, including
the marked traces. Start with the path on $I+j$. To get each
missing internal edge, extend at an endpoint in the desired block
or use two free points of the block. Indeed when $|I|=2$ every
other block has at least three points, so a block meeting this
path only at its middle point still has an available pair.
No stable ordinary site $S$ can have $\gamma$. If $j\in S$ then
$S$ misses $I$, meets $Q$ in at most two points covered by some
$x,x'$, and misses some $y\in R$. Thus $v+(A-x-x'+y)$ misses $S$.
If $j\notin S$ use $v+(B-y-y'+x)$ in the same way. Delete $\gamma$.
All stable sites still have a name, since stable sites through
$v$ needed two. This leaves $n-9$ names, contradicting Schrijver.

## Chains and the choice of labels

Use [signed faces and dual cells](rainbow-pairs.md#signed-faces-and-alternating-words)
on the $N$ ordinary points over $\mathbb F_2$. A nonempty face
$(A,B)$ has dual dimension $d=N-|A|-|B|$. Its permitted complex
has positive vertices $+P(B)$ and negative vertices $-P(A)$, never
using both signs of one name in a simplex. We construct $d$-chains
$F(A,B)$ in this complex commuting with sign reversal, sending
vertices to vertices and satisfying
$$
          \partial F(A,B)=\sum_{\rho\gtrdot(A,B)} F(\rho)
                            \quad(d>0).                     \tag{3}
$$
This is impossible by the
[alternating-word calculation](rainbow-pairs.md#counting-interlacing-pairs):
with zero defect terms the parity of the alternating simplices
of the sum at each dimension stays odd from zero through $N-1$,
but the name complex has dimension $b-1<N-1$.

On any face with an allowed ordinary site on at least one side
choose one such side, compatibly with reversal. Label by the signed
name of a site chosen on that side. Use the simplicial image of
the subdivided dual cell, dropping degenerate simplices. Throughout
a chain opposite labels come from disjoint sites, and all signs are
permitted. We specify the site choice as a function of its side
alone. This ensures that a flag giving a nondegenerate simplex
with only positive labels must grow by positive points at every
step. Adding a negative point between positive labels would leave
the label unchanged. The analogous rule holds for negative labels.

Fix one point of each ordinary block, writing $x\in Q,y\in R$
for the respective choices on blocks denoted $Q,R$. On any side
containing an allowed site choose a five-set avoiding the fixed
point of every ordinary block fully contained in that side. This
is possible. If there is one such block we have at least six
points, and two or more such blocks leave at least five points
after dropping all their fixed points. Every site chosen this
way is allowed.

## The positive simplex

Take disjoint ordinary sets $A,B$ of sizes five and four,
containing ordinary blocks $Q,R$ respectively, in either order
of their sizes.
There are $d=b-2$ unused points. Suppose $D=P(A)$ has size $d$.
The flags starting with a positive enlargement and growing only
by positive points **give coefficient zero on the positive facet
on $D$**.

Indeed these flags give the subdivision of the simplex on the
unused points. Its vertices are nonempty subsets $J$ of those
points and its labels are the choices on $A\cup J$. All chosen
sites omit $x$ and miss $B$. Thus all miss the column site
$v+(B-y+x)$, which needs two names. If every name of $D$ appears,
the labels therefore lie entirely in $D$. Assume this from now on.

By (1), $P(A-x)=D$. For each unused $t$ we have
$$
                g(t)=f(B-y+x+t)\in D .                       \tag{4}
$$
On the face omitting $t$, every label differs from $g(t)$ by
disjointness. We can replace the labeling by the simplicial map
sending each unused vertex $s$ to $f(A-x+s)$. In fact these are
the old singleton labels. The linear homotopy keeps each proper
face omitting $t$ in the face missing $g(t)$. Thus the maps have
the same top coefficient by the prism boundary formula, since the
target has dimension $d-1$ and the boundary homotopy misses the
interior.

A nonzero coefficient now requires a bijection, so the label at
each $t$ must be $g(t)$ and these names exhaust $D$. But $A-x+y$
misses every $B-y+x+t$ and also $v+(B-y+x)$. Those sites use all
$b$ names, a contradiction.

## Filling the cells without a site

Proceed by increasing dimension on faces with neither side
containing an ordinary allowed site. The boundary in (3) is a
cycle by cancellation. All these faces have $d\ge N-10\ge2$.
For unequal palettes the permitted complex is a cone on any signed
name occurring in just one sign. For equal palettes it is a sphere,
so filling is possible if their size differs from $d$. In the
equal-size case $d$ the boundary is a top cycle, determined by its
coefficient on any one facet. We will use the all-positive facet.
When the boundary is zero take the zero filling. Choices are made
in opposite pairs.

By (1), an obstruction can only occur with sizes $55,54,44$
up to reversal. Indeed a side of size at least four gives
$|P|\le b-1$, a five-set here gives $|P|\le b-2$ via its good
four-subset, and if both sides have size at most three then $d>b$.
We detail the extra conditions on fillings used at following stages.

Whenever all immediate enlargements have ordinary labels, the
boundary in (3) is the image of the subdivided signed sphere on
the unused $d$ points. If all labels lie in a signed sphere on $d$
names, nonzero degree forces the positive immediate labels to
biject onto those names, and the negatives to use the same name
at each opposite point. Indeed the map is homotopic to the
simplicial map on the unused points using just those labels, as
in [the rainbow calculation](rainbow-pairs.md#both-sides-full).
On a flag old and new labels come from the respective disjoint
sides. They remain compatible even when a different site inside
an immediate side is chosen, provided its label is still in the
same sphere. Thus when all alternative labels belong to this
sphere, the bijection conclusion holds for all such choices.

### Both sides of size five

Take $A,B$ as in (2). Equal palettes of size $d$ give
zero boundary by the degree calculation, since every alternative
label at an immediate coface lies in this palette, and (2) is
impossible.

When $P(A)=P(B)=C$ of size $d+1=b-2$, fill **omitting both
the all-positive and all-negative facets on $C$**. By (1)
we have $P(A-x)=P(B-y)=C$. Every positive label omits the name
of $B-y+x$ by the choice of sites, and every negative label omits
the name of $A-x+y$. Both omitted names lie in $C$ and are distinct
by disjointness. Cone to the negative vertex of the first name.
This avoids both facets.

One extra convention for unequal palettes is useful. Suppose
$P(A)$ is a proper subset of $P(B)$, with $|P(B)|=d+1$.
Cone to a positive name of $P(B)\setminus P(A)$, preferring one
already occurring positively in the boundary labels. With this
convention if the filling contains the all-positive facet on $P(B)$
then either **every name of $P(B)$ occurs among the positive
boundary labels** or
$$
 |P(A)|=d,\qquad f(A-x+y)
                 \ \text{is the sole name in }P(B)\setminus P(A). \tag{5}
$$
In fact if the positive labels omit a name, adding an
already used name cannot give the facet. When no such
choice exists, all boundary labels lie in $P(A)$ in either sign,
requiring $|P(A)|=d$ and nonzero degree there for the facet to occur.
The negative immediate labels $f(B-y+t)$ then exhaust $P(A)$.
Their sites all miss $A-x+y$, whose name lies in
$P(B-y)=P(B)$ by (1). This proves (5). Use the convention
symmetrically under reversal, exchanging the blocks and the fixed
points as necessary.

### Sizes five and four

Suppose $A$ contains an ordinary block $Q$ and
$P(A)=P(B)=C$ of size $d=b-2$.
We check the all-positive coefficient of the boundary.
A negative immediate enlargement $(A,B+j)$ having ordinary sites
has only negative labels at its initial vertex. If instead $B+j$
has no such site, the preceding fillings cannot contribute the
all-positive facet on $C$. Indeed their positive palette $P(B+j)$
is contained in $C$, with equality handled by the equal-palette
convention. Only positive immediate enlargements remain.

If $B$ contains an ordinary block $R$, the positive simplex
gives zero by (4). Otherwise every chosen positive site misses
$B+x$. This is an allowed site because $B$ misses $Q$ and $x$
cannot complete any other ordinary block. Its name lies in
$P(A-x)=C$, so the positive labels do not exhaust $C$. This
proves zero boundary.

### Two four-sets with at least one good extension direction

Here the common palette $C$ has size $d=b-1$, so neither side is a
good four-set. A side containing no ordinary block contains
a marked trace. Every one-point extension of such a side is an
allowed ordinary site. Indeed if there is a three-point ordinary
block all marked traces have size three, and otherwise all ordinary
blocks have size four. Orient such a side positively as $A$.

If $B$ is also of this kind, nonzero boundary forces
$f(A+t)=f(B+t)=c_t$ on the unused points, exhausting $C$. If
$B$ contains an ordinary block, we still claim that nonzero boundary forces
$f(A+t)=c_t$ exhausting $C$. Indeed the negative immediate
enlargements have positive palettes $P(B+t)$ of size at most
$b-2<d$, so cannot give the positive facet. In the part of the
boundary coming from positive immediate enlargements, the
all-positive flags grow only by positive points. We can replace
the labels on this positive simplex by the map sending $+t$ to
$+f(A+t)$ without changing its all-positive coefficient.
To check this, the vertices of its subdivision are the nonempty
sets $J$ of unused points. Choose any $t\in J$ and use the stated
label there. On each proper face omitting $j$, all old and new
labels belong to $P(B+j)$, so the homotopy on that face cannot
contribute the full positive facet. The usual straight-line
homotopies within faces and between the two labelings give equality
of the image chains in top dimension, by the prism boundary
formula. The target is the positive simplex on $C$, of dimension
$d-1$. The new map has nonzero coefficient only for a bijection.

We may orient the pair so that for some $y\in B$ every
$B-y+t$ on an unused point $t$ is good. If $B$ contains an
ordinary block choose any $y$ in that block. Otherwise both
sides contain a marked trace and we have the bijection in
both orientations. Choose $B$ containing a size-three trace,
and $y$ in that trace. The only problem could be a size-two
trace with one point in $B$ and one unused. Then take the
other side instead, which is disjoint from the size-two trace
and also contains a size-three trace.

Each $v+(B-y+t)$ misses all $A+s$ for $s\ne t$ unused. It thus
requires $c_t$ and the one name outside $C$. But $A+y$ is allowed
and misses all these column sites, a contradiction.

### Two ordinary blocks

It remains to handle sides containing ordinary blocks. Since
at most one ordinary block has size three we can orient so that
$A=R$ is a block and $B$ contains a block $Q$,
with $P(A)=P(B)=C$ and $|C|=d=b-1$. Take any unused point $i$.
Put
$$
             D=P(A+i),\qquad L=\{\text{labels chosen on sides
                          containing } A+i\text{ and avoiding }B\}.
$$
Here $D\subsetneq C$ by (1). Also $L\subsetneq C$, since all these
chosen sites miss $v+(B-x+y)$, which requires two names.
We fill the coface $(A+i,B)$ by coning to a positive name
$c\in C\setminus D$. We can choose $c$ so that the filling
**omits the all-positive facet on $C$**.

Indeed, to give that facet the boundary of this coface must
contain the positive ridge on $C-c$. Its ordinary positive
enlargements could contribute only when $L=C-c$, and if $D=C-c$
their total contribution is zero by the positive simplex argument
(4). The other enlargements $(A+i,B+j)$, with $j\ne i$ unused,
could contribute only if $P(B+j)=C-c$, by (1). Their negative
palette $D$ lies inside $C-c$, with equality giving zero contribution
by the equal-palette convention. In case of proper containment,
either all of $C-c$ occur among the positive labels of this
enlargement, which again requires $L=C-c$, or (5) forces
$$
            |C\setminus D|=2,\qquad
            f(A-y+i+x)\in(C-c)\setminus D .
$$
Call a contribution satisfying this last display exceptional.
There is at most one $c$ giving an exceptional contribution,
since the indicated site has a single name. If there is none,
avoid the at most one $c$ with $L=C-c$ when there are at least
two options. For a single option $D=C-c$ and both contributions
vanish as just proved. Otherwise, if there is an exceptional
contribution, take the other candidate $c'=f(A-y+i+x)$. We cannot
have $L=C-c'$, since $v+(B-x+y)$ would need $c'$ and the name
outside $C$, yet misses $A-y+i+x$. This verifies the claimed choice.

These choices are consistent. We use this convention only with
the five-set containing $R$, and its four-subset $R$ is fixed,
so there is just one parent requiring it. Make the sign-reversed
choice on the reversed face. Negative immediate cofaces of
$(A,B)$ cannot contribute the positive facet as their positive
palette is smaller than $C$. The boundary is zero. This finishes
(3) and proves the theorem.
