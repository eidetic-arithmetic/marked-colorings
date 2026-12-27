# Removing directions with even dependence

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## An unrestricted number of ordinary directions

In an antipodal coloring of the edges of $Q_{d+2}$ distinguish
two directions $A,B$. Opposite edges have opposite colors.
Write $a,b$ for the distinguished bits. Their own two edge-color
functions can be arbitrary. Here is a different sufficient condition
from the [bounded block theorem](Two-Directions.md#the-theorem).

Suppose the remaining directions can be ordered $1,\ldots,d$ so
that the ordinary edge colors have the following binary formulas
$$
 c_i(a,b,x)=\alpha_i a+\beta_i b+\sum_{j<i}v_{ij}x_j+
                        f_i(x_{i+1},\ldots,x_d).
$$
Require only
$$
                           f_i(z)=f_i(\bar z).
$$
In particular all the $f_i$ can be nonlinear. **There is a
monochromatic antipodal geodesic in each color.**

For affine ordinary directions the order test just asks to remove
one direction at a time having an even number of dependencies among
the remaining ordinary directions. These dependencies can be
asymmetric. For example the ordinary dependencies can be complete
bipartite in both directions with one part even, by removing the
other part first. There need be no bound on the size of a connected
component.

## Making both exceptional colors independent of a bit

We give a lemma that applies to more general ordinary colors.
Suppose that with $a,b$ fixed arbitrarily, **from each start** $x$
in the ordinary cube one can reach $\bar x$ by flipping each
ordinary bit once with red edges then blue edges. Either run
may be empty. Suppose this remains true when one ordinary bit
$i$ is held fixed, with the complement then taken just on the
others. Finally suppose at each fixed $x$ both colors occur
among the four choices of $a,b$ for $c_i$.

**Lemma.** Under failure of the red antipodal geodesic conclusion,
at each $x$ the two distinguished directions have opposite colors,
independent of $a,b$, and **both ignore bit $i$**.

In the [two-direction implication](Two-Directions.md#implications-between-the-two-directions)
take $C$ all ordinary directions. For every $a,b,x$ we have
$$
             A_b(x)\ \Longrightarrow\ B_a(\bar x)
                         \ \Longleftrightarrow\ \neg B_{1-a}(x),
$$
where the literals assert redness. Thus at $x$ there cannot be red
edges of both distinguished directions for any two choices of the
subscripts. The same holds for blue by complementation. Each
direction therefore has a fixed color at $x$, opposite to the
other. Write $h(x)$ for the color of the first. In particular
$h(\bar x)=1-h(x)$.

If $h$ changes on flipping $i$, choose the endpoint $x$ where
$A$ is red. Put $M=\{i\}$, $y=\overline{x^i}$, where superscript
$i$ flips bit $i$. Choose $a,b$ so the $i$-edge in layer $(1-a,b)$
is red at $x$. The sorted path exists with bit $i$ fixed. Thus
$B_a(y)$ is red, impossible since $h(y)=h(x)$. This proves the
lemma.

## Sorted paths and contraction

In the theorem the sorted paths always exist. Indeed treat $a,b$
as constants. If the first edge in direction 1 is red at $x$, use
it first. Otherwise use it last, when it is still blue by complement
invariance of $f_1$. In both cases apply the same argument to the
remaining directions with bit 1 held fixed. We also get the sorted
paths with direction 1 omitted and its bit prescribed.

Assume failure and $d>0$. Since $f_1$ is complement invariant,
antipodality gives $\alpha_1+\beta_1=1$. Hence the lemma applies
with $i=1$. Say $\alpha_1=1$, exchanging $A,B$ if necessary.
The color $c_1$ toggles when $a$ changes, while the $A$-color
ignores bit 1. [Contract](Affine-Edge-Paths.md#contracting-two-bits)
by setting $x_1=a$, using the old $A$-color on the combined
direction. At that step choose the order of the two flips that
makes both edges have this color. A red antipodal geodesic on
the smaller cube would lift to one on the original cube.

The new coloring is antipodal and has the same form, since the
only changes to the remaining ordinary functions are additions of
$v_{i1}a$. Repeat. At $d=0$ the lemma's first argument still forces
opposite constant colors on the two directions, contradicting
antipodality. This proves existence in red, hence also in blue.

## The corresponding test on Johnson sets

In the [empty-pair construction](Affine-Edge-Paths.md#emptying-one-pair)
distinguish one more direction $A$, with arbitrary colors. Consider
the induced edge colors in the other directions. It suffices that
they have the displayed form without the $b$ terms. Indeed the
[antipodal extension](Affine-Edge-Paths.md#the-exact-obstruction-in-the-next-dimension)
adds direction $B$. The difference between the two layers on each
ordinary direction is constant by the complement invariance of its
$f_i$, giving the required $\beta_i$. Therefore the original edge
coloring has the common-start dichotomy, proving one change on the
Johnson graph.
