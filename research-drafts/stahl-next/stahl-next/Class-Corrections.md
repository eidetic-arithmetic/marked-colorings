# Removing all cubic interactions inside classes of directions

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Give the $m$-sets of $2m$ points an antipodal binary coloring
of degree at most three over $\mathbb F_2$ in the point
indicators. Choose just one perfect matching, writing $y$ for
a set $A$ of its directions containing every cubic term, and
$x$ for the remaining directions. On the transversals write
$$
                  h(y,x)=F(y)+x^\top B y+q(x),
                  \qquad V=\operatorname{polar}(q)
$$
with $q$ quadratic. Define
$$
                       C=B^\top\ker V.
$$
On $A$ call $i,j$ equivalent if $e_i+e_j\in C$. This is
transitive by addition.

**If each cubic term lies in one equivalence class, there is
a one-change geodesic to a complement.** There is no bound on
the number of classes, their sizes or the quadratic interactions
within or between them.

For example, when the $x$ variables have no mutual interactions
and each has exactly two neighbors in $A$, those neighbor pairs
give a graph on $A$. Its components are exactly the equivalence
classes. Arbitrary cubic terms within components are allowed,
subject to the assumed antipodality.

We prove a stronger version for arbitrary antipodal colorings.
Assume $F$ is a sum of functions of the separate classes plus
a quadratic. When fixing to singletons all but at most one
$A$ pair per class, assume the remaining coloring is quadratic
in the singleton choices on every pattern of pair counts.
These two assumptions suffice. For cubics the last one follows
from [independence of cubic coefficients from the other counts](Matching-Sections.md#a-cubic-test-and-parallel-classes).
If $A$ is empty use the
[matching theorem](Matching-Sections.md#the-theorem) directly.

## Two kinds of substitution

In a square of color sum one, the step across either diagonal
lifts to a two-flip path with exactly the same number of
changes. Indeed for equal ends one intermediate color agrees,
and different ends work through either intermediate. Thus when
a mixed second difference is constant one we may identify the
two bits up to any additive constant. In reversing a sequence
of such substitutions every ordinary flip lifts through the
successive squares. This is the
[projection rule](Cubic-Support.md#projecting-the-quadratic-directions-onto-any-specified-set).

Initially keep the classes above, each with one designated
direction called its marker. Maintain a partition into unions
of classes. Within each part there are current $y$ coordinates,
each representing a disjoint nonempty set of original $A$
directions which have been identified, up to constants. Its
marker always represents a **single original direction** to
which **no** exterior direction has been assigned. Each
current $y$ coordinate may have exterior $x$ variables
assigned to it, except the markers. All interactions between
parts, and all interactions involving remaining $x$ variables,
are quadratic.

Perform either operation whenever possible.

* If a remaining $x_i$ interacts with a nonmarker $y_j$, put
  $x_i=y_j+\delta_i$ and remove $x_i$.
* If two $y$ coordinates in different parts interact and
  at least one is a nonmarker, identify their bits and
  merge their parts. Retain an untouched marker as the
  marker of the union. Indeed the part contributing a
  nonmarker has its marker outside the identified pair.

An interaction in either rule means a present quadratic
term. No higher term contains both variables in question,
so the square rule applies. The required form is preserved.
In particular, higher terms from merging two parts now
belong to the union. Each step removes a coordinate and
preserves antipodality.

The entire list of substitutions is valid for **all**
values of the exterior constants $\delta_i$ in the first
rule. Changing such a constant can change only affine terms
in the current formula, and an identification preserves this
property. The identifications in the second rule can all be
made with zero additive constant.

At termination put $u$ for the nonmarker $y$ coordinates,
$r$ for the markers, and $z$ for the unassigned exterior
variables. The coloring has the form
$$
                \sum_D f_D(u_D,r_D)+G(r,z),                    \tag{1}
$$
where $D$ runs over the final parts and $G$ is quadratic.
Each $f_D$ has constant complement difference. Indeed its
complement difference is independent of $u_D$ by antipodality
of (1), then independent of the single bit $r_D$ by invariance
under complementation. This holds for every choice of the
exterior constants.

## Free control of every nonmarker change

Varying the exterior constants can add **any prescribed
linear part on $u$** to (1). Additional affine changes on
$r,z$ are permitted here.

To see this, map a vector on original $A$ coordinates to
the vector of its sums on the sets represented by the
current $y$ coordinates. The image of $C$ contains the
difference of any two units in one final part. It does at
the start by definition. Under identification, the two
parts being merged have a common image coordinate. The
differences within the images of the two parts therefore
generate all differences in their union. In particular
the image restricted to $u$ is the whole space, by taking
differences against markers.

For $w\in\ker V$, replacing $x$ throughout by $x+w$ adds
the linear term $(B^\top w)^\top y$ and a constant to the
**original** formula. After the substitutions this linear
term has precisely the image just computed. On the other
hand this replacement amounts to changing $\delta_i$ by
$w_i$ on the assigned coordinates and translating $z$ on
the others. Translating $z$ affects no coefficient on $u$
by (1). Thus changing the assigned constants alone achieves
the desired addition on $u$.

## A final quadratic crossing

Fix any starting bits and order for the flips of all $u$
coordinates. By the free control just proved choose exterior
constants making all these flips monochromatic. Indeed their
changes are adjusted individually by the added linear
coefficients on $u$. Keep this choice.

For each part $D$ the resulting path in $f_D$ flips all
nonmarkers and holds the marker fixed. Reverse the path and
complement its vertices in this part. It stays monochromatic
by constant complement difference, and its final choices on
$u_D$ remain as before while $r_D$ is reversed. Consequently
we have monochromatic prefixes ending with **any** choices
of $r,z$, with the same terminal $u$. Changes of starting
color are harmless. These prefixes use ordinary flips and
so lift through every substitution.

Keep the original coordinates of the terminal $u$ and their
assigned exterior directions fixed. The remaining pairs are
exactly the actual markers and the unassigned $z$. Complementary
transversals on this remaining block have opposite colors.
Indeed each is the complement in the full ground of the start
of a monochromatic prefix to the other. At most one marker
per original class remains, so by the section hypothesis
the [matching theorem](Matching-Sections.md#the-theorem)
supplies a one-change crossing of this block between some
complementary transversals. Choose a prefix ending at its
start. The concatenation uses every original point once
and has just one change, proving the theorem.

## A test allowing an initial set of contractions

For a point cubic one can even start with a collection of
**disjoint pairs of directions** of $A$, each pair having
quadratic coefficient one and belonging together to no cubic
term. Join their endpoints in the partition by equivalence
classes, merging classes along these pairs. Suppose

* each resulting part has an original direction outside all
  the selected pairs, and
* every cubic term is contained in a resulting part.

Then the conclusion still holds. First identify the two
coordinates in each selected pair. Earlier identifications
cannot change the constant second difference at a disjoint
pair. The resulting formula is a sum within the new parts
plus quadratic interactions. The image of $C$ already contains
all unit differences in each new part by the same common
image coordinate argument. Designate one untouched marker
per part and run the proof from there. At the end at most
one marker of each new part survives, so no cubic term occurs
on the last block. This gives the required quadraticity there
on every pair-count section.
