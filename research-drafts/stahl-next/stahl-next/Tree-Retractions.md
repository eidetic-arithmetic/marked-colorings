# Removing intermediate visits from tree paths

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Signed tree weights](Tree-Path-Counts.md#the-signed-weight-of-a-tree) ·
[One-change forests](Exchange-Forests.md#the-forest-theorem)

## A uniform projection to geodesics

Put $n=2m\ge4$ and $l=n-1$. Take all ordered paths
$X_0,\ldots,X_l=\bar X_0$ in the middle Johnson graph whose
exchanged pairs form a tree on the $n$ points. Use the signed
weights
$$
                  \sigma(P)w(T),\qquad
                  w(T)=\prod_i(d_i(T)-2)!!
$$
from the [reflection calculation](Tree-Path-Counts.md#the-signed-weight-of-a-tree),
normalized by a common sign to make their sum positive. Divide
by the sum to obtain a signed measure.

**Under this measure the sequence**
$$
           X_0,X_2,\ldots,X_{2m-2},X_l
$$
**is uniformly distributed on all $n!$ ordered geodesics to a
complement.** In particular every other sequence has total signed
mass zero. This holds for arbitrary tests of the actual sets, prior
to any coloring.

We give local cancellations for this assertion and for arbitrary
selections of disjoint consecutive pairs of steps. With colors
imposed, the same cancellations force a nonsingularity condition on
moving branches between the components of a one-change forest.

## The local rules

Choose $k\ge1$ disjoint consecutive pairs of steps, and hide
the intermediate vertex of each pair. Fix the resulting visible
sequence of sets. There are three rules for summing over the lifts
to tree paths.

1. If any hidden pair has disjoint exchanges the sum is zero.
   Indeed its two steps can be interchanged. The signed exchange
   operators commute and the one-forms anticommute. Whether this
   case applies is visible from distance two between the
   corresponding sets.
2. Otherwise the visible path uses single exchanges throughout.
   Its edges form a forest $F$ with $k+1$ components, with the
   $k$ edges to be expanded marked. **If any component contains
   two marks the sum is zero.** The cancellation exchanges the
   two centers through which these steps are expanded.
3. In the remaining case there is one unmarked component $R$.
   All lifts have the same sign. The absolute sum is
   $$
         2^k |E(R)| (n-k)(n-k+1)\cdots(n-2)\,w(F),                \tag{1}
   $$
   with the product after $|E(R)|$ empty for $k=1$.

The rules concern visible sequences admitting at least one lift.
For rule 2, replacing incident edges $it,tj$ in a tree by $ij$
cuts the number of edges by one and preserves the forest property.
The degrees stay odd. We can do this successively for all the
chosen pairs.

Conversely, for a marked edge $ij$ of $F$ choose a center $t$
outside its component. There is exactly one valid order of the
exchanges $it,tj$ performing the original step through $t$.
Indeed the first exchange must use the endpoint whose initial
status differs from that of $t$. Draw an arrow from the component
of $ij$ to that of $t$. Precisely the choices for which the
arrows form an undirected tree on the components give tree lifts.
Connectivity follows by first observing that both endpoints of
every edge of $F$ are still connected, and then passing to the
components. The number of edges now gives the assertion, including
the impossibility of a loop or repeated arrow edge.

## The sign of a change of centers

Here is the orientation calculation for the last two rules.
Use $z_i=dx_i/x_i$ at a point where all coordinates of the sphere
are nonzero. For a marked exchange $ij$ through $t$, the two
one-forms together with the two signed exchange coefficients
give, up to a nonzero factor independent of $t$ and a positive
factor $x_t^2$, the exterior product
$$
        (z_i-z_t)\wedge(z_j-z_t)
             =(z_i-z_j)\wedge(z_j-z_t).                          \tag{2}
$$
Indeed the two incident forms are multiples of the two differences.
Their sign with the exchange coefficients is fixed by the
$dx_i\wedge dx_j$ coefficient, which is $-x_t^2$ times the
corresponding direct two-form coefficient, by the
[detour calculation](Radial-Forests.md#an-exact-derivative-counting-detours).
This uses both possible initial statuses of the center.

Move all first differences in (2), and all differences for
unmarked steps, to the front in a fixed order. These are exactly
the edge differences of $F$. Modulo their span, $z_j-z_t$ is the
difference of the variables for the two components of the arrow.
The signed weight thus depends in sign on the wedge of the
ordered arrow differences, up to a factor common to the visible
sequence. Integration preserves the sign by the
[tree wedge formula](Tree-Path-Counts.md#the-signed-weight-of-a-tree).

For two arrows with the same tail, interchanging their centers
interchanges just two factors of this last wedge. It preserves
every degree of the lifted tree and negates the sign. This proves
rule 2 by fixing the two marks in advance. In rule 3 the arrows
point along a tree toward $R$, with one arrow for each other
component. In the basis of differences from $R$ the determinant
of the arrow differences in tail order is always one, by ordering
children before parents. This proves the common sign.

## The mass of a surviving sequence

Write $a_D=|E(D)|$ in each component. If a point of degree $f$
in $F$ is used $b$ times as center, its factor in the ratio
$w(T)/w(F)$ is $f(f+2)\cdots(f+2b-2)$. For a component $D$ with
$q_D$ incoming arrows the sum over choices of their centers
therefore gives $2^{q_D}(a_D)_{q_D}$, where $(x)_b$ denotes a
rising factorial. Indeed the initial sum of the degrees is $2a_D$
and increases by two with each choice.

In the Prüfer word of the tree on the $k+1$ components write
$b_D$ for the multiplicity of $D$. Then
$q_D=b_D+[D=R]$. Summing over the words of length $k-1$ thus
gives
$$
           2^k a_R\left(1+\sum_D a_D\right)_{k-1}.
$$
Here the rising factorial identity follows by successively
choosing the letters with weights initially $a_D+[D=R]$,
increasing the chosen weight by one each time. This proves (1).

For the projection in the first section take $k=m-1$ and pair
the first $2m-2$ steps. The surviving visible paths must be
geodesics, since their length is $m$. All the geodesics have
lifts by rule 3, and relabeling the points preserves the signed
weight and acts transitively. This proves the projection.

## A necessary test at moving branches

Now impose any antipodal signing $h$. By the
[winding identity](Exchange-Forests.md#a-winding-identity) the
total signed weight of the paths changing at every step is
nonzero. Use the same pairs of steps as for the projection,
but initially retain the order of every pair with disjoint
exchanges. Contract each incident pair to a marked edge.
There exists an all-changing tree path with **both** of the
following properties.

* For every disjoint pair, the other order gives two
  color-preserving steps.
* For every component $D$ of the contracted forest, form a square
  zero-one matrix. Index its rows by the marked edges in $D$ and
  its columns by their actual centers in the tree path. Enter
  one if expanding the row edge through the column center gives
  two changes of color, zero otherwise. **Each such matrix is
  nonsingular over the reals.**

In particular, replacing the disjoint pairs by their other orders
and keeping the marked edges contracted gives a path with just
the final step changing color. Its forest comes with the displayed
test at every group of marks lying in a common component.

To prove this, partition the tree paths by allowing two operations
before imposing color conditions. Interchange the order within
any disjoint pair, and permute the centers of the marked edges
in any one component. The components, their marks and the sets at
the ends of every two-step interval are unchanged. A center
permutation preserves the component tree as an undirected graph
and hence gives valid lifts. All the permuted centers in a group
belong to distinct components, so these operations act freely
and independently.

In any class contributing to alternation, all two-step intervals
have endpoints of the same prescribed color. For a disjoint
pair the two orders have opposite signs, so exactly one must
give two changes for its class to have nonzero sum. For the
marked pairs the sign of a center permutation is its ordinary
permutation sign by (2), and the absolute weight is unchanged.
The sum over the allowed permutations is therefore the determinant
of the stated matrix, up to the common sign and weight. A class
of nonzero sum exists, proving both claims.

The matrix condition still allows several marks in one component.
If colors at all the hidden visits are ignored, the same matrices
are all ones and rule 2 is recovered.
