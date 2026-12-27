# Contracting many cubic directions at once

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## A test on a single matching

Color the $m$-sets of $2m$ points antipodally. On one matching
let the transversal polynomial $h$ have degree at most three
over $\mathbb F_2$. Write $T$ for its alternating trilinear
form, so $T(e_i,e_j,e_k)$ on distinct units is the
corresponding cubic coefficient.

Partition the directions into singletons and doubletons
$A_1,\ldots,A_n$. Write $w_i$ for the indicator of $A_i$.
Use these two conditions.
$$
\begin{array}{lll}
 T(w_i,w_j,w_k)=0 & & \text{for all }i,j,k,\\
 T(e_a,e_b,w_j)=0 & & \text{for every }A_i=\{a,b\}
                                     \text{ and every }j.
\end{array}                                                    \tag{1}
$$
For each doubleton distinguish one end $b_i$ and let $a_i$
denote the other. Use the matrix on doubletons and the vector
$$
       M_{ij}=T(e_{a_i},e_{b_i},e_{b_j}),\qquad
       q_i=\Delta_{a_i}\Delta_{b_i}h(0),
$$
where $\Delta_a$ denotes the binary difference under flipping
bit $a$. Take any solution
$$
                    M\delta=\mathbf1+q.                       \tag{2}
$$
Put $z=\sum_i\delta_i e_{b_i}$ over the doubletons and set
$$
                     g(u)=h\left(z+\sum_i u_i w_i\right).
$$
This is an antipodal quadratic. Use its graph on the $n$
parts with an edge for each nonzero quadratic coefficient.
Each component has a constant complement difference on its
own coordinates. Call it odd if that difference is one.

**Theorem.** If there is just one odd component, the coloring
has an ordinary one-change path on the matching cube. For a
point cubic it suffices that **at most one odd component
consist entirely of doubletons**. In this version the path
can use the rest of the middle layer.

Neither condition in (1) demands that the two members of a
doubleton be absent together from the cubic terms. A simple
way to ensure both conditions when there are no singletons is
to require invariance of $T$ under the permutation exchanging
the ends of all doubletons simultaneously. In the first
expansion triples then cancel with their images. In the
second expansion the two terms cancel. With singletons it
suffices in addition to check the terms with three fixed
directions and those with a whole doubleton and one fixed
direction.

## Lift and proof

The first condition in (1) gives the claimed degree of $g$ by
taking third differences. Complementing $u$ complements every
original bit. For each doubleton $A_i=\{a,b\}$ the affine
function $\Delta_a\Delta_b h$ has linear part $T(e_a,e_b,-)$.
Thus on the restricted cube this function equals $q_i+(M\delta)_i$
by the second condition in (1). Its value is one by (2).
Every ordinary step of $g$ in direction $i$ now lifts without
an extra change. The square on $a,b$ has odd color sum, so
for equal diagonal ends one intermediate agrees and for
different ends either intermediate works. **All the
restrictions can be imposed simultaneously.** In the
middle of a two-flip lift no condition on the other
squares is needed.

Write $g$ as a sum on its graph components. Antipodality
implies constant complement difference on each by independent
variation. In particular every vertex degree is even, from
the linear terms of that difference. The
[quadratic order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
gives ordinary paths with no change on the even components and
a sole change at any specified vertex on each odd one. This
proves the first assertion.

For the second assertion choose an odd component to execute
in full, using the all-doubleton one if present. There is
always at least one odd component. In every other odd
component choose a singleton for its change. Rotate the
order to put that change last, appending the removed prefix
complemented in this component. Before the last step either
orientation of the singleton is available with all other
terminal values fixed, by reversing and complementing the
monochromatic prefix. Execute the full components and the
prefixes by the lift above. The remaining singletons can
be oriented freely. They are an even checkerboard since
each of their flips changes the color.

There is no cubic term on these remaining directions by
(1). For a point cubic the same holds in all pair-count
sections on those pairs by the
[third difference test](Matching-Sections.md#a-cubic-test-and-parallel-classes).
Use the [matching theorem](Matching-Sections.md#the-theorem)
for a monochromatic crossing between some complementary
transversals and take the prefixes ending at its start.
The only change is in the full odd component.

## Any number of disjoint tetrahedron boundaries

Suppose the cubic terms on the matching are the four triples
of each of any number of disjoint four-sets. Pair the four
directions within each such set in **any** of the three
ways, leaving all others as singletons. Conditions (1) hold
and (2) always has a unique solution. Indeed each four-set
contributes two doubletons, and the corresponding block
of $M$ is
$$
                       \begin{pmatrix}0&1\\1&0\end{pmatrix}
$$
with no interactions between blocks. The resulting graph
can be read off even before solving for $\delta$. Two parts
are adjacent precisely when the total of the original
quadratic coefficients across them is odd. Any cubic terms
contributing to that edge would have to come from the same
four-set. There the sum of four triples is
$$
                   x_a x_b(x_c+x_d)+x_c x_d(x_a+x_b),
$$
which has no interaction across the two parts after the
substitutions.

In particular connectivity of this graph for **any** of
the pairings suffices, with arbitrary linear terms and
arbitrary colors off the matching cube. For a point cubic
it suffices that all but at most one of its components
meet the singleton directions. The sharper odd-component
test in the theorem is also available. These are sufficient
conditions. The unconditional
[two-boundary theorem](Two-Tetrahedra.md#the-theorem)
requires further arguments even for two four-sets.

## Overlapping cubic terms

Here is a family with unrestricted overlap on the doubletons.
On each $A_i$ write its two bits as $u_i,u_i+y_i$, and put
$y=(y_1,\ldots,y_n)$. Choose any functions $P_i$ of degree
at most two with $\sum_i P_i$ constant one, and a cubic
$R(y)$. Use
$$
                       h=R(y)+\sum_i u_i P_i(y).
$$
This is antipodal. The first condition of (1) holds since
complementing a part changes only its $u_i$. The square sum
there is $\Delta_{y_i} P_i(y)$, so the second condition holds
as well. At any simultaneous solution of
$\Delta_{y_i}P_i(y)=1$ for all $i$, the projected color is
affine, with change vector $P(y)$. One nonzero entry suffices.
One can also add a quadratic in the $u_i$ whose graph has
even degrees, adjusting the required constant sum by its
edge parity. This adds precisely that graph to the projected
color without affecting the square equations. Thus with a
connected even-degree graph every solution of the square
equations works, independently of $R$ and of all the linear
terms consistent with antipodality.

## Letting the order set the square sums

Here is a stronger test requiring **only the first line**
of (1). Denote the doubleton indices by $I$ and write
$d=|I|$. Use any starting offset $z$. The compressed polynomial
$g$ defined above still has degree at most two. Write $V$ for
its polar matrix. On the restricted cube the doubleton square
sums are
$$
       s_i(u)=\Delta_{a_i}\Delta_{b_i}h\left(z+\sum_j u_jw_j\right)
             =q'_i+\sum_j L_{ij}u_j,
       \qquad L_{ij}=T(e_{a_i},e_{b_i},w_j).
$$
The $i$th entry in row $i$ of $L$ vanishes.

Fix an order of the parts, denoted by $<$. For any matrix
$N$ with all $n$ columns and rows indexed by some of the parts
define
$$
        W(N)_{ij}=
        \begin{cases}
           N_{ij}&i<j,\\
           \sum_{k<i}N_{ik}&i=j,\\
           0&i>j .
        \end{cases}
$$
**If**
$$
               \operatorname{rank}
               \begin{pmatrix} V&W(V)\\L&W(L)\end{pmatrix}
                          \ \ge\ n+d-2,                          \tag{3}
$$
**there is an ordinary one-change path on the matching cube**,
independently of the linear terms in $g$ and the constants
$q'_i$.

Indeed process the parts in the indicated order, placing each
at the front or at the back of the list already built. Use
a bit $t_j=1$ for a front insertion. Record the vector $c$
of changes on the resulting path of $g$ from $u$ to its
complement and the vector $s$ of square sums at the instant
of use for each doubleton. These vectors together are affine
in $u,t$ with linear part the displayed matrix. A front
insertion toggles exactly the comparisons with earlier
indices, giving the stated columns.

The possible pairs $(c,s)$ form an affine subspace of the
hyperplane $\sum c_i=1$, of codimension at most one in it
by (3). The following good pairs affinely span that hyperplane.
$$
                 (e_j,\mathbf1)\quad(1\le j\le n),
        \qquad (e_j,\mathbf1+e_j)\quad(j\in I).
$$
The differences give all even translations in the first
factor and every unit translation in the second. Over the
binary field a codimension-one affine subspace meets any
affinely spanning set, since its complement is a parallel
affine subspace. So some good pair is attained. The only
square allowed to have sum zero is the one where the
compressed path already changes color. That step lifts
through either intermediate. All others lift as before.

One may also test the good pairs directly against this
affine system for any rank. The rank in (3) is a convenient
condition uniform over the constants.

## An unbounded example with varying square sums

For any odd $n\ge5$ use the order $1,\ldots,n$ and take
$V$ to be the complete graph. For $3\le j\le n-1$ make
the following indices doubletons, prescribing the indicated
row of $L$.
$$
               i(j)=\begin{cases}
                         j+1&j\text{ odd},\\
                         j-3&j\text{ even},
                     \end{cases}
            \qquad L_{i(j),*}=e_{j-1}^\top+e_j^\top .
$$
These $n-3$ indices are distinct. Make one of the three
remaining parts a doubleton with any allowable row of $L$,
leaving the last two as singletons. Then $d=n-2$ and (3)
holds.

In fact $V$ has image the even space and is the identity
on it. The columns of $W(V)$ are even. Thus we can keep
$c$ fixed by varying $t$ and adding $W(V)t$ to the start.
The resulting linear variation of the prescribed square
sum in row $i(j)$ is $t_{j-1}+t_j$. To check this, write
$$
                   (W(V)t)_k=\sum_{l>k}t_l+(k-1)t_k.
$$
For odd $j$ the two neighbors are before $i(j)$ and their
front-insertion contributions to $W(L)t$ cancel. For even
$j$ they are after it and contribute $t_{j-1}+t_j$.
Combining with the displayed formula gives the assertion
in either case. These $n-3$ forms are independent, adding
to $n-1$ independent changes, as needed.

For explicit realizations use coordinates $u_i$ on singletons
and $u_i,u_i+y_i$ on doubletons, taking $z=0$. Start with
the complete-graph quadratic in $u$. For each prescribed
row $i=i(j)$ add $y_i$ times the sum of the three edge
monomials on $i,j-1,j$ plus $y_i u_i$. The added function
is invariant under complement, since $y$ stays fixed and the
triangle quadratic changes by one. Add a linear term in $u$
of the appropriate parity to make the whole polynomial
antipodal. This gives the claimed $V,L$, with zero extra row.
In every prescribed row the square sum varies on every
fixed-offset compressed cube. The first line of (1) holds
because the formula is quadratic in $u$ at each $y$.
