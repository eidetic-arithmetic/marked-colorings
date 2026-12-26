# Programming exact denominators at degree four

Use the [allowance convention](tight-amplifier.md#a-six-vertex-step).
An allowance $q$ prices every prescribed pair of size-$s$ lists at
distance $t$ at exactly $3s+\lceil t/q\rceil$ when the graph contains
a triangle. The edge between the marks can also be inserted, giving
the unmarked price $3s+\lceil s/q\rceil$.

## A programmable interval

For every $h\ge0$ one planar host on $14+75h$ vertices has two fixed
marks and $9h$ switches forming a matching away from the marks.
All settings have exact allowances and the set of allowances is
$$
                      [6,29\cdot 2^h-23]\cap\mathbb Z .
$$
The graphs are 2-connected, of maximum degree four or less, treewidth
at most three and pathwidth at most four. This includes the full host
with the marks joined, so one plane straight-line drawing suffices.

The small end is a genuine restriction. The
[obstruction below](#the-first-two-settings-exclude-every-larger-denominator)
rules out the whole interval starting at one. At degree five
[that interval is attainable](keyboard.md). Whether the start at six can
be lowered to two in these bounds is open here.

### A reset

Start with input pair $A,B$ and use seven new vertices $C,D,Y,V,H,L,W$.
Take triangles $AYV$ and $HLV$ sharing $V$. Join $W$ to $Y,B$.
Join each output $C,D$ to both $H,W$. Make $YL$ optional.
With this edge absent the allowance goes from $q$ to $q+2$.
With it present the allowance becomes two.

Indeed, on $3s+\delta$ names, the intersection $H\cap W$ avoids $V,Y,B$.
It therefore has size at most $d(A,B)+\delta$. If $YL$ is present,
it avoids the whole triangle $YLV$ and has size at most $\delta$.
Since the output union avoids $H\cup W$, we have
$$
                        d(C,D)\le |H\cap W|+\delta.
$$

These four blocks suffice for all the extensions. Each digit is one
name. The last row is only for the absent setting.

| $s$ | $\delta$ | $A$ | $B$ | $C$ | $D$ | $Y$ | $V$ | $H$ | $L$ | $W$ |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 0 | 0 | 0 | 0 | 0 | 1 | 2 | 1 | 0 | 2 |
| 1 | 1 | 0 | 0 | 0 | 3 | 1 | 2 | 1 | 0 | 2 |
| 2 | 1 | 01 | 01 | 01 | 35 | 23 | 45 | 26 | 01 | 46 |
| 1 | 0 | 0 | 1 | 1 | 2 | 1 | 2 | 0 | 1 | 0 |

For requested distance $t$, use the second and third rows to supply
$\min(t,2\delta)$ on disjoint palettes, using at most $\delta$ spare
names. Any remaining distance costs one input change per unit in the
last row. Fill to fold $s$ with the first row. Rename the output lists
simultaneously, and apply the input allowance.

Both outputs have degree two. The inputs gain two edges at $A$ and one
at $B$. With both temporary edges $AB,CD$ and the switch present,
a path decomposition of width three introduces the vertices in order
$A,B,V,W,Y,L,H,C,D$, dropping past vertices after their last later
neighbor and retaining the outputs. For a plane drawing start with
the pentagon $ABWYV$ with chord $AY$. In the exterior along the path
$WYV$ draw a path $WCHV$. In the region between these paths place
$L$ adjacent to $Y,V,H$. On the other side of $WCH$ add $D$ adjacent
to $W,C,H$. Even without the switch and $CD$, the temporary input
edge makes the piece 2-connected. The pentagon remains, the path
$WCHV$ has both ends on it, and $L,D$ each have two neighbors there
or on the path.

### Adding two independent allowances

Concatenate two disjoint graphs by identifying one output of each.
Keep the two remaining ends. The allowances add. Necessity follows
from the triangle inequality. Given the two end lists, interpolate
the shared list by exchanging just enough names along their difference
to split the distance within the two budgets. Each part extends on
the very same palette.

For geometry include a temporary edge on each of the three pairs
among the ends and the shared vertex. Attach both graphs to this
triangle along their temporary edges, then drop those two edges.
This preserves planarity and treewidth at most three. The identified
vertex has degree four. For pathwidth retain the leftmost end during
the path decomposition of the appended graph. Thus appending a graph
whose decomposition from its marked pair to the other end needs bags
of size at most four uses bags of size at most five in total.

Write $S_j$ for a diamond followed by $j\ge1$ resets. Its order is
$4+7j$ and its possible allowances are
$$
                          2,4,\ldots,2j,2j+1 .
$$
The last reset used gives the even choices. With all switches absent
the value is $2j+1$. The initial diamond needs a single bag, so the
appending rule applies to each $S_j$.

### The word

Start with the [fixed-denominator graph](tight-amplifier.md#reading-the-denominator)
for six, on thirteen vertices. At each stage take the six-vertex
doubling step, then one reset, then append independent copies of $S_7$
and $S_1$. Those copies together add exactly every integer from four
to eighteen. The cost in new vertices is
$$
                    6+7+(53-1)+(11-1)=75 .
$$
When the stage reset is used, the returns are $[6,20]$. Otherwise
they are $[2q+9,2q+23]$. These integer intervals give the transition
$[6,M]\mapsto [6,2M+23]$, as the first return without a reset is 21.
The switches use fresh internal vertices each time.

Throughout the construction the graph with the temporary edge between
its ends is 2-connected. This follows by gluing along a common edge
and deleting it, as each side supplies an alternative path between
the ends when needed. In a concatenation the two old end edges can
be replaced by the single new end edge. After a vertex deletion on
one side, the other side and the new edge supply the missing old end
edge when its two endpoints survive. Deleting the shared vertex
leaves the two sides connected by the new edge. At the very end
subdivide the temporary edge once. The common neighbor costs nothing
because any two lists leave at least $s$ names outside their union.
It also permits the closing edge, bringing both final degrees to four.
One more bag on the two marks and this neighbor suffices.

## The first two settings exclude every larger denominator

Let a host have nonadjacent marks $a,b$, with any optional edges
disjoint from the marks. Assume the full host with the closing edge
$ab$ has maximum degree at most four and no $K_5$ minor. The switches
need not form a matching. Suppose settings with allowances one and
two both exist, each admitting a proper three-coloring with the marks
equal. Then **no** setting of allowance $q\ge3$ admitting such a
coloring exists. This applies with either planarity or treewidth at most
three. The proof uses only the three-colorability of the settings
before closing, the corresponding joined prices, and the fixed edges
at the marks.

By the [common-neighborhood bound](neighbors.md#sharpness), the first
setting has an edge $uv$ in the common neighborhood of $a,b$.
Indeed with an independent common neighborhood the joined fractional
price is at most $15/4$. Thus $a,b,u,v$ induce a $K_4$ in the full
joined host. The second setting omits $uv$. Each of the four vertices
has at most one neighbor outside this block. No connected component
of the full exterior touches all four, by contraction.

### Three contacts

Call the exterior neighbors of $a,b,u,v$ their contacts when present.
Consider any setting without $uv$ whose exterior is three-colorable.
In a three-coloring with the closing edge present, $a,b$ take distinct
colors and $u,v$ take the third. Unless one exterior component touches
$a,b$ and one of $u,v$, there is always such a coloring.

To see this, if every component touches at most two block vertices,
fix the colors of the block and permute colors independently on each
component to avoid the forbidden colors at its contacts. Two
prescriptions each forbidding one color can always be met by a
permutation of three colors. If one component touches $u,v$ and only
one of $a,b$, first color that component. Use a common color on $u,v$
avoiding their contacts, then a different color at the touched mark
avoiding its contact. Give the other mark the remaining color.
Any leftover single contact can be accommodated by permutation.

Consequently in the second setting a component touches, say,
$a,b,u$. The fourth vertex $v$ has at most one independent attachment.
Write $P,Q,T$ for the lists at the contacts of $a,b,u$, respectively.
Given a fold-$s$ exterior coloring on $3s+\delta$ names, extension to
the closed block, allowing a permutation at the separate attachment
of $v$, is equivalent to
$$
                          |P\cap Q\cap T|\le\delta.                 \tag{1}
$$
The triangle $abu$ misses their common names. Conversely take the list
of $u$ outside $T$ containing $(P\cap Q)\setminus T$. In the exterior
of this list the two pools avoiding $P$ and $Q$ have size at least
$s$ each, with union of size at least $2s$ by (1). Choose disjoint
$s$-sets from them for $a,b$, and copy $u$ at $v$. The separate
component, if present, may permute its names.

### What allowance two forces

At $s=1,\delta=0$, (1) forces the three contacts to have a common
color in every proper three-coloring of the exterior. If they are
three distinct vertices they form an independent set. Replace each
color by three names. At the three contacts replace three different
members of their common list, one at each contact, by the same spare
name. Now (1) holds for $s=3,\delta=1$, impossible at allowance two.
If the contacts are a single vertex, (1) forces $s\le\delta$, which
also contradicts allowance two.

There are therefore two distinct contact vertices $x,y$ with $x$
occurring twice. In the exterior they must have adjacent common
neighbors $p,r$. Otherwise the
[common-neighborhood bound](neighbors.md#sharpness) at $s=7$ and
distance four gives exterior lists at $x,y$ on $21+3$ names.
Their intersection has size three, so (1) holds at $\delta=3$,
contradicting $\lceil 7/2\rceil=4$.

### Other settings

Any setting of the claimed larger allowance again omits $uv$ and
needs the same three attachments. The component touching $a,b,u$
in the full exterior cannot touch $v$, so no other triple can replace
it. If the five diamond edges $xp,xr,yp,yr,pr$ survive, $x,y$ differ
in at most $\delta$ names. Equation (1) then requires $s\le2\delta$
for a closed coloring, impossible at the larger allowance.

If any of the five edges is absent, the exterior has a proper
three-coloring separating $x,y$. In the full exterior $x$ has only
the two neighbors $p,r$ since it also has two contacts with the block.
Each of $y,p,r$ has at most one additional neighbor outside the diamond.
If $x$ has lost an edge, recolor it to differ from $y$.
Otherwise keep a proper coloring off the diamond.

* If $pr$ is absent, give $p,r$ a common color avoiding their at most
  two outside neighbors. Give $y$ a different available color and
  $x$ the third.
* If $pr$ remains and, say, $yp$ is absent, give $y,p$ a common
  color avoiding their outside neighbors, give $r$ a different
  available color and $x$ the third.

This separation permits a closed three-coloring by (1), again
impossible. The obstruction follows.

The [checker](tight-amplifier-switch.py) includes the reset table,
the switch intervals and the local choices in the obstruction.
Run with Python 3 and NetworkX.

~~~bash
python3 -B tight-amplifier-switch.py
~~~
