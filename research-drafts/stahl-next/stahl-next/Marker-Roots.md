# Eight representatives and additional pairs

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## A local obstruction with four additional pairs

Let $h$ be an antipodal binary coloring of the $m$-subsets of
$2m$ points. A one-change path is a shortest path to a complement
with just one change of color. Let $D$ have eight points. Take
$r$ disjoint pairs off $D$, and split the remaining points into
sets $x,\bar x$ of equal size. For a four-set $R\subset D$
and a transversal $z$ of the $r$ pairs, call $(R,z)$ successful
if there is a monochromatic geodesic
$$
              R\cup z\cup x \longrightarrow R\cup z\cup\bar x.
$$
The route may depend on both arguments.

**Theorem.** Suppose $R,S\subset D$ are four-sets at distance
two. Suppose all $(R,z)$ are successful and their colors form
a checkerboard, so changing any single choice on the pairs
reverses the color. If even **one** $(S,z_0)$ is successful
and $0\le r\le4$, there is a one-change path.

With $r=0$ this is the [eight-point obstruction](Eight-Point-Roots.md#a-restriction-at-one-endpoint).
Here is a finite proof for the other cases. Write $B$ for $D$
together with the extra pairs and put $k=4+r$. On $k$-sets in
$B$ consider the ordinary binary coloring
$$
                          g(T)=h(T\cup x).
$$
For each successful choice $T=R\cup z$ or $S\cup z_0$ we have
$g(B-T)=1-g(T)$ by antipodality. We impose no complement rule
on other sets.

Suppose the conclusion fails. For each successful choice the
following are necessary.

1. No monochromatic geodesic starting at $T$ or at $B-T$ has
   length $k-2$. In fact both are successful, the latter by
   antipodality. Prepending the corresponding monochromatic
   path ending on the $x$ side would give length $m-2$,
   [which suffices](Cut-Paths.md#relation-to-instability-in-consensus).
2. No geodesic in $B$ from $T$ to $B-T$ changes color just
   once. Otherwise prepend the path from $\bar x$ to $x$ at $T$.

For the [finite test](marker_roots.py), number the eight points
from zero and use bit masks 15 and 51 for $R,S$. This is possible
by the intersection size. Label the remaining pairs in order,
putting the first choice in $z_0$ each time. Normalize the color
of $(R,z_0)$ to true. Try either sign for $(S,z_0)$.

For each of these roots $T$ take separate reachability variables
from its two ends. At a set $X$ let $d=|X-T|$. On an edge
$Y\to X$ increasing distance, propagate reachability from the
left when $g(X)=g(T)$ up to distance $k-2$, and in reverse
from the right when $g(Y)\ne g(T)$ down to distance two.
Forbid reaching either cutoff. For $3\le d\le k-2$ forbid
simultaneous reachability of $Y$ from the left and $X$ from
the right. Their paths and this edge would give the prohibited
one-change path. These clauses are necessary by taking actual
monochromatic reachability as the witness.


All eight formulas are unsatisfiable. Here are the counts with
CaDiCaL 2.1.2 and the [ordered RUP checker](square_rup.cpp).
The last two columns give checked inferences for the two
colors of $(S,z_0)$.

| Pairs | Variables | Clauses | Same | Different |
|---:|---:|---:|---:|---:|
| 1 | 1,764 | 11,262 | 5,009 | 5,050 |
| 2 | 10,164 | 119,630 | 31,879 | 32,429 |
| 3 | 65,208 | 1,165,158 | 204,532 | 205,892 |
| 4 | 450,450 | 11,011,172 | 2,875,165 | 2,640,942 |

The generator writes clauses to disk as they are created. To
run just the last line pass `--first 4` to the Python command.

~~~sh
g++ -O3 -std=c++17 square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B marker_roots.py --checker /tmp/square_rup
~~~

## A way to synchronize just one of the choices

Here is the application to quadratic sections. Pair all points
outside $D$, with $R,S$ as above. On the transversal cube let
the two row colors be $f,g$, both quadratic with the **same**
polar matrix $V$. On every fixed pattern of pair counts suppose
the second row is quadratic in the singleton choices.

Let $r$ count the bad components of $f$ in $V$. These are
components with even degrees throughout whose whole flip changes
color. Choose one marker pair in each, with index set $I$.
Write $b_f,b_g$ for the two linear terms. A sufficient condition
for a one-change path is
$$
          r\le4,\qquad
          \sum_{j\notin I}(b_f+b_g)_j=0 .                      \tag{1}
$$

Fix the markers arbitrarily at $z_0$. On all other coordinates
the restricted first row has no bad component. Indeed deleting
the marker from a bad component leaves each nonempty branch
with an odd degree at a former neighbor of the marker. Now
the [order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
gives a monochromatic transversal geodesic in the first row.

Apply the [common order theorem](Common-Orders.md#the-theorem)
on these remaining coordinates. The two restricted linear
terms still differ by the restriction of $b_f+b_g$, since the
same fixed bits and polar matrix occur in both restrictions.
Prescribe no changes on the first row. Prescribe one change
on the second in each component where the restricted linear
terms have different sums, and none elsewhere. These targets
satisfy the component conditions and the number of prescribed
changes is even by (1). As in [the simultaneous reversals](Plane-Components.md#reversing-the-two-paths-together),
pause at each change and reverse both component paths together
as needed to meet a monochromatic crossing of the even
checkerboard in the second row. This crossing exists by the
[matching theorem](Matching-Sections.md#the-checkerboard-step).
Thus from the **same** transversal $x$ on the remaining pairs,
a monochromatic crossing works in each row, with the first
staying on its cube.


The second row now needs no further change. On the first row
we can toggle **any** marker while keeping $x$ unchanged.
Within its original bad component, reverse the path on that
component and complement all its bits, including the marker.
The other bits in that component had all been flipped, so
their starting choices return to their old values. The
component complement changes color by one independently of
the bits. This works independently across the original
components by additivity. Hence every $(R,z)$ is successful
with checkerboard colors and $(S,z_0)$ is successful, as
required by the local theorem.

## Eight odd blocks with up to four even blocks

Consider an antipodal coloring quadratic in point indicators
on each count section of eight odd blocks and at most four
even blocks. Group the eight odd blocks into four pairs. On
each of these four pairs round up on one block and down on
the other, taking half in the even blocks. Label the up choices
by four bits $a$. Assume that for all eight choices of a
specified parity, the color comes from **one common quadratic**
on these whole sections.

**There is a one-change geodesic in every rank.**

Fix one rounding $R$ of that parity. Choose one representative
per odd block and match everything else within blocks, so as
to leave at most four bad components in row $R$. This is the
[block repair bound](Even-Block-Minors.md#a-bound-preserving-an-arbitrary-minor)
with the empty minor. The four-sets taken from the eight
representatives now give eight rows with the same polar $V$.
Choose a marker set $I$ for $R$ as above. For any row $a$ let
$b_a$ denote its linear term. The function
$$
                       a\longmapsto\sum_{j\notin I}(b_a)_j
$$
is affine on the three-dimensional parity class. Indeed the
cross terms between the representatives and the transversal
choices are bilinear in the common quadratic. At least four
choices give the value for $R$. After discarding $R$ and its
complement we can still take $S$ at distance two from $R$.
This is exactly (1). Fixing a pattern of pair counts always
fixes the block counts in row $S$, including in the
checkerboard crossing. This proves the assertion.

## Four linear factors with eight odd coefficient classes

Suppose on the middle layer
$$
                        h=Q_0+\sum_{j=1}^4 L_j Q_j
$$
over the binary field, with affine $L_j$ and quadratic $Q_j$
of degree at most two. Label each point by the vector of its
four linear coefficients in the $L_j$. If **eight labels have
odd multiplicity and at most four further labels occur**, every
antipodal coloring of this form has a one-change path.

If a factor has odd support the [complement substitution](Cubic-Paths.md#three-linear-factors-on-the-whole-layer)
eliminates it in favor of the three-factor format, covered by
[the three-factor theorem](Plane-Components.md#the-theorem).
Otherwise the eight distinct odd labels sum to zero. We claim
they can be paired with the same difference in all four pairs.


On the eight indices, the even subsets with label sum zero
form a binary space of dimension at least $8-5=3$, containing
the whole set. Every nonempty proper member has size four,
since the labels are distinct and the space is complement
closed. Choose two members $A,B$ independent modulo the whole
set. Then $A,B,A\triangle B$ have size four. The four cells
defined by membership in $A,B$ have size two each. Their sums
are all equal since $A,B$ and both complements have sum zero.
These cells give the claimed pairing.

Use the coefficient classes as blocks and this pairing of
the odd classes. Across the eight rounding choices of fixed
parity, each $L_j$ has a fixed value, since changing one choice
adds the common difference to the vector of values. This gives
the common quadratic. Elsewhere fixed counts always suffice
for quadraticity. The block result applies.

The argument also works with arbitrarily many factors if the
odd labels split into four pairs with a common difference,
subject to the same bound on the number of additional even
classes. The next obstruction in this method is to keep a
second successful row when the first has five or more bad
components. On eight odd blocks with unrelated section
quadratics even the common polar matrix may be unavailable.


## Why equality at complements alone is insufficient

Here is a barrier to extending the synchronization argument
by discarding the common polar hypothesis. On four pairs let
$a,b,c,d$ be the transversal choices in that order and set
$$
 f=ab+ac+ad+bd,\qquad
 g=ab+ac+ad+bc+a+b+c .
$$
Off the transversal cube give $f$ constant value zero and
$g$ constant value one. Both have quadratic count sections,
and both polar graphs are connected. Number the starts by
$a+2b+4c+8d$. Equal colors at opposite transversals occur for
**both** functions at $5,7,8,10$. There is no common start
for monochromatic crossings even allowing the full layer.

Indeed for $f$, the start 5 has color one, and all four
one-bit neighbors have color zero, as do all off-cube
neighbors. This excludes 5 and its complement 10. For $g$
the start 7 has color zero, and all one-bit neighbors have
color one, as do all off-cube neighbors. This excludes 7 and
its complement 8. For the intersection of the endpoint tests,
$f(x)+f(\bar x)=a+c$ and $g(x)+g(\bar x)=1+a+d$. Thus these
four cases exhaust the possibilities.
