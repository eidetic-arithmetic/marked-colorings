# Four fewer independent corrections than cubic directions

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The bound

Use a binary antipodal point cubic on a middle layer, with
one perfect matching, directions $A$ containing its cubic
support, and the matrices in
[Radical-Corrections](Radical-Corrections.md#the-rank-condition).
Write $r=|A|$.

**There is a one-change geodesic to a complement if**
$$
                  \operatorname{rank}[V\ B]-\operatorname{rank}V
                               \ge r-4 .
$$
Equivalently it suffices that $C=B^\top\ker V$ have codimension
at most three in the even-weight space $E$ on $A$. The case
of codimension at most two was proved in the linked result.
Here we treat codimension three. We use cubicity for handling
the last case of four labels.

## Labels on the directions

Suppose the conclusion fails. The odd-weight vectors modulo
$C$ form an affine three-space over $\mathbb F_2$. Label each
$i\in A$ by the image $\ell_i$ of its unit vector there.
Write $L$ for the set of labels and $D$ for the points not
in $L$. The labels affinely span since the differences of units
span $E$. Sums of odd numbers of labels are read in this
affine space, and sums of even numbers as translations.

Use any [projection with one reserved direction](Cubic-Support.md#projecting-the-quadratic-directions-onto-any-specified-set).
The projected coloring $H$ on the $A$ cube is antipodal and
has the original cubic terms. For any ordinary path to a
complement let $d$ be the sum of the labels of its changing
directions. **Always $d\in D$.** Indeed all linear corrections
from $C$ are [available](Radical-Corrections.md#corrections-present-under-every-projection),
so a unit image would permit one change. In particular
$4\le |L|\le7$.

Join two distinct labels by an edge if some two directions
with those labels have mixed second difference not identically
zero in $H$. Each edge difference belongs to $D+D$. In fact
at a setting where the second difference is one, take the
two flips first. Interchanging them toggles both change bits
and produces two points of $D$ with the given difference.
The function $H$ splits as a sum on the components of this
graph, since every mixed term across components is absent.
Each component has constant complement difference by
antipodality.

## A test with two actual pairs

Select two directions $a,b$ with distinct labels. As in the
[two-reserve argument](Radical-Corrections.md#reserving-two-directions),
assign exterior variables to directions except $a,b$ as long
as possible, then to $b$ alone until the one-reserve projection
at $a$ is complete. If this last stage is nonempty it supplies
the extra correction $e_a+e_b$. In that case
$$
                  d+\ell_a+\ell_b\in D                         \tag{1}
$$
for **every** path value $d$ of this projection.

Suppose (1) is impossible for at least one path. Hence both
$a,b$ remain single original pairs. We obtain a contradiction
provided the labels of $a,b$ lie in different components and
some path value has the form
$$
                           d=\ell_a+\ell_b+\ell_c                \tag{2}
$$
for a third direction $c$. Indeed vary the assignment constants
using $C$ to leave changes exactly at $a,b,c$ on that path.
This adds only affine terms to $H$, preserving its components.
In the two components containing $a,b$ rotate the respective
orders to put those changes last. For a rotation append the
removed prefix complemented within that component. Hold back
these last two steps, and perform all other steps. This prefix
has one change, whether $c$ lies in one of these two components
or elsewhere.

Either final orientation of each held pair is available with
all other final choices fixed. Reverse and complement just the
prefix in that component. Its number of changes is preserved,
even when it contains the $c$ step. Each of the held flips
still changes color, by additivity and constant complement
difference. Thus the projected color is checkerboard at these
four corners.

As in the two-reserve argument, on the actual $a,b$ pairs
together with the unassigned exterior pairs the complementary
transversals now have equal colors. This block is quadratic
on every pair-count section by cubicity, since only two $A$
pairs are free. Use a monochromatic crossing from the
[matching theorem](Matching-Sections.md#the-theorem) and
lift a prefix to its start, keeping the unassigned choices
fixed during the prefix. This proves the test.

## Five to seven labels

* With seven labels $D$ is a singleton. Choose any two
  distinct labels for $a,b$. There are no graph edges,
  (1) is impossible, and $d+\ell_a+\ell_b$ is a label.
* With six labels $D$ is a coset of a line. The other three
  cosets are full sets of labels. Choose $a,b$ in different
  full cosets. Graph edges stay within cosets and (1) is
  impossible. The point $d+\ell_a+\ell_b$ is in the third
  full coset.
* With five labels $D$ spans an affine plane. Let $a$ have
  the only label in that plane and take $b$ in the parallel
  plane outside it. Graph edges stay within planes and (1)
  is impossible. Again $d+\ell_a+\ell_b$ is in the full plane.

In every case (2) holds and the test applies.

## Edges on four labels

Now $L$ is an affine basis. Put $s=\sum_{\ell\in L}\ell$,
a translation vector. Then $D=L+s$. Its four points are an
affine basis as well. They contain no affine plane and their
six unordered pair differences are distinct.

We show that the label graph of **any** projection has an
isolated vertex. We first exclude disjoint label edges.

Consider two disjoint pairs of directions giving two distinct
label edges. If their second differences can be one at the
same setting, the two pairs can be placed as consecutive
two-step segments meeting at that setting. Each can be
reordered independently, since the second difference is
independent of its own two bits. The four resulting values
of $d$ form an affine plane, impossible. The two edge
differences used here are distinct because $L$ is an affine
basis.

In particular suppose there are edges on disjoint pairs
of labels. Choose one witnessing pair of directions for
each. Their nonzero second differences are affine by
cubicity. Having no common one forces them to be nonconstant
and complementary. Indeed two independent linear parts permit
both prescriptions. Their common nonzero linear part misses
all four directions. Choose a direction $k$ in its support.
Its label belongs to one of the two edges, say the first.
The first pair together with $k$ gives a cubic term. Replace
in the first pair the direction of $k$'s label by $k$.
This new pair still gives the first edge by that cubic term.
Its second difference cannot be complementary to the second
pair's, since the former is independent of $k$ and the latter
depends on $k$. This contradiction proves the exclusion.

The only pairwise intersecting edge family on four labels
without an isolated vertex is the full three-edge star.
Suppose this is the graph. For each leaf choose a witnessing
pair, one of its directions in the center and one in this
leaf. The second difference depends only on bits of the
center and this leaf, since a term involving another leaf
would join two leaves. At least half the assignments of the
center bits permit a one on this pair, since its second
difference is nonzero and affine. Thus some center assignment
allows two different leaf edges simultaneously, with the
two leaf assignments chosen independently.

If their center directions differ, these two disjoint pairs
of directions already give the forbidden plane. If both use
the same center direction, take the three flips consecutively.
Each leaf flip may be placed before or after the center flip
independently. Interchanging the leaf flips changes no bits
of the change vector. Moving either across the center toggles
the two corresponding change bits, independently of the other
leaf. Once again there is a plane in $D$. This proves the
isolated vertex assertion.

## Using a fixed cubic term

If every cubic term has all its directions at one label, the
[class theorem](Class-Corrections.md#the-theorem) already
applies. Otherwise choose two distinct labels occurring together
in a cubic term. Write them as $i,j$. This edge persists in
every projection. Select $a,b$ of the other two labels for
the two-reserve test.

In the resulting graph $\ell_a,\ell_b$ lie in different
components. They cannot be adjacent by the disjoint edge
exclusion. If connected by a longer path they and the edge
$i,j$ would leave no isolated vertex. The edge $i,j$ realizes
two path values at difference $i+j$. In $D$ the unique pair
at this difference is $s+i,s+j$. Translating either of these
by $\ell_a+\ell_b$ lands in $L$, so (1) fails. Also $s+i$
is the sum of $\ell_a,\ell_b,j$, giving (2). This final
contradiction proves the bound.
