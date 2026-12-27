# Two additional losses on the seven-by-five split

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Keep the [seven-by-five setup](Five-Partners.md). The ground
is $U+T$ with $|U|=7, |T|=5$, all $W$ mark units on $U$,
and the demand at $S$ is $1+e(S)$. Rows are triples of $U$,
columns are edges of the complete graph on $T$.

**Theorem.** Suppose $W+2$ colors lose exactly 92 units on the
$(3,2)$ layer. Then the restriction is a copy of a
[seven-point optimum](Odd-Split.md#equality-on-seven-points)
with exactly two memberships removed. Even after adding one
arbitrary intersecting color, the loss on the $(3,2)$ and $(2,3)$
layers together is at least 90.

In particular, a strict improvement on 90 would require each
color to occur at least **four** times on this layer. Indeed,
otherwise deletion of that color leaves at most 92 losses, and
the cases [90](Odd-Split.md#allowing-an-arbitrary-extra-color),
[91](Five-Partners.md) and 92 are all excluded.

## The row possibilities

For each row apply the [three-partner argument](Five-Partners.md#every-triple-can-choose-among-three-partners).
The budget per row is now six. For every threshold strictly
above the minimum loss and at most the maximum, its contribution
is $3(h-t)$ for $h$ edges reaching the threshold and $t$
triangles among them. For every target triangle whose minimizing
edges have different palettes, charge a further three.
Whenever the threshold contributions alone sum to six, every minimizing
edge in every triangle gives an optimal pullback in the
three-partner argument. Indeed there is then equality in the
average with no room for a minimum pullback to exceed nine.

The [triangle table](Five-Partners.md#counting-triangles) gives
the following complete possibilities. Choose a **default palette**
in each row, on at least six edges. The last column is the sum
of the ten losses less ten times the loss of the default.

| Type | Default edges | Remaining edges | Difference |
|---|---|---|---:|
| Constant | All ten | None | 0 |
| Increase | Eight or nine | One or two, with higher loss | 1 or 2 |
| $G$ | Outside a triangle | That triangle, with higher loss | 3 |
| $B$ | All but one | One edge, with lower loss | $-1$ |
| $V$ | A complete graph on four points | The complementary four-edge star, with lower loss | $-4$ |

Indeed $h-t=1$ requires $h=1$, and $h-t=2$ requires
$h=2,3,6,9$. At three edges one needs a triangle and at six
a complete graph on four points. For the latter, if all five
points occur, deleting a vertex of degree one or two leaves at
most five edges on four points, hence at most two triangles,
and destroys at most one. Two distinct thresholds must both
have $h=1$.

Here are the palette details.

* A constant loss row has constant palette, since a varying
  color gives at least three mixed triangles by the table.
* In an increase row the minimizing edges are connected by
  incidence. Adjacent minimizing edges have the same palette
  except possibly in one charged triangle when there is just
  one exceptional edge of cost one. Even in that case two edges
  of the charged triangle meeting at $x$ can be connected via
  a minimizing edge from $x$ to a point outside it. The two
  new triangles are uncharged.
* In the last three types all six units are spent by the
  threshold. The lower edges again have one palette by incidence.
  The higher edges have one palette too, by triangles lying
  entirely among them. For $B$, the complete graph on five
  points minus one edge is connected by such triangles, since
  it is the union of two complete graphs on four points sharing
  a triangle. Every palette of these types occurs in an optimal
  pullback, so the lower loss is zero and the higher loss is one.
  In particular the palettes never exceed demand.

All defaults together give intersecting families on $U$. For
two disjoint rows a color cannot occur on six edges of each.
For example, a family of six edges on five points contains two
disjoint ones, and at most four edges meet both. Write $D$ for
the total default loss on $U$, so $D\ge9$.

## Two disjoint rows of type G

The following observation lets us switch several rows away from
their defaults at once. Call a $G$ row exceptional if it is
disjoint from at least three increase rows of cost two each.
Suppose two disjoint $G$ rows $A,C$ have a color $k$ in both
higher palettes. Their higher triangles must coincide, since
two distinct triangles contain disjoint representatives.
We claim that **at least one of these rows is exceptional**.

Let $J$ be the common triangle on $T$, writing $J$ also for
its three vertices. Let $w$ be the spare point of $U$ outside
$A,C$. In the three-partner construction at $A$, fix the two
deleted points outside $A$ and map the points of $A$ bijectively
to $J$ by $\phi$. The other two ordinary points map to $T\setminus J$.
All three choices for the image of $A$ are optimal, since
its higher triangle is exactly the triangle of available images.
In each pullback $k$ occurs at $A$, a site with one loss.
By the seven-point classification $k$ must therefore be a
weight star centered at some point of $A$.

For $a\in A$ put $X_a=(A\setminus\{a\})+w$. Its image is
$J\setminus\{\phi(a)\}$. Define a zero-one matrix on $A\times J$
by putting a one at $(a,z)$ when $k$ is absent at
$X_a+(J\setminus\{z\})$. Along each bijection $\phi$ exactly
one entry is one, at the star center. This forces all ones to
form a single full row or a single full column. Indeed averaging
over bijections gives three ones in total, and two ones cannot
lie in different rows and different columns.

In the full-column case $k$ occurs on exactly two edges of $J$
at each $X_a$. It cannot occur on any edge outside $J$ there,
since $X_a$ is disjoint from $C$ and only edges inside $J$ meet
all three edges of $J$. By the row table, occurrence on exactly
two edges requires an increase row of cost two. Thus $C$ is
exceptional. In the full-row case the star center $x\in A$ is
fixed across these pullbacks.

Repeat with $C$. If neither row is exceptional, both centers
$x\in A,y\in C$ are fixed. The row $\{x\}+(C\setminus\{y\})$
then has $k$ on every edge between $J$ and $T\setminus J$.
Indeed in the reduction at $A$ its image consists of $\phi(x)$
and one outside point, and both identifications can be relabeled
freely. By symmetry the disjoint row $\{y\}+(A\setminus\{x\})$
has the same property. Two such crossing edges can be disjoint,
a contradiction.

## A random choice of palettes on seven points

Let $H$ count exceptional $G$ rows. Set aside every $B$ row
disjoint from one of these, say $L$ rows. Then $L\le H$ since a
triple has just four disjoint neighbors and at least three are
already increase rows for each exceptional row. Write $g,b,v$
for the numbers of remaining $G,B,V$ rows respectively, and
$P$ for the total positive cost of the increase rows. Thus
$$
       2=10(D-9)+P+3(g+H)-(b+L)-4v.                     \tag{1}
$$

Choose independently a uniform $s\in U$ and a uniform $z\in T$.
Start with the defaults and make the following changes.

* For $V$ rows containing $s$, use the lower palette.
* For remaining $B$ rows containing $s$ whose special edge
  contains $z$, use the lower palette.
* For remaining $G$ rows avoiding $s$ whose higher triangle
  avoids $z$, use the higher palette.

These choices are intersecting on $U$. To see this, a common
color at disjoint rows would have to occur on two sets of
target edges with every edge on one side meeting every edge
on the other.

The new $V,B$ choices share $s$. A four-edge star used at $V$
can conflict with neither a default nor a triangle, since only
the edges of the star meet all its edges. A new $G$ triangle
cannot conflict with any default, since only its own three edges
meet it throughout. Nor can two new $G$ palettes conflict, by
the preceding observation. For a new $B$ edge $E$, all seven
edges meeting $E$ are needed to conflict with a default of
size seven. A default of size six is a complete graph on four
points and has an edge disjoint from $E$. Hence the only possible
conflicting default belongs to a $G$ row with triangle on
$T\setminus E$. If the two rows are disjoint, this $G$ row
avoids $s$, is nonexceptional by the choice of the $B$ row,
and switches to its higher palette. No switched $G$ triangle
can conflict with $E$, since $z\in E$ is outside the triangle.

Taking expected loss gives
$$
        9\le D-\frac37v-\frac6{35}b+\frac8{35}g.
$$
Substitution into (1) yields
$$
       2\ge P+3H-L+\frac57(g+b)+\frac27 v.
$$
If $H>0$, then $P\ge6$, impossible. Thus $H=L=0$.

## Finishing the count

Using (1), the last inequality and integrality gives the following
list. One can loop over $g+b\le2$, $v\le7$, $P\le2$ and require
$2-P-3g+b+4v$ to be a nonnegative multiple of ten.

| $g$ | $b$ | $v$ | $P$ | $D-9$ |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 2 | 0 |
| 0 | 0 | 2 | 0 | 1 |
| 0 | 0 | 7 | 0 | 3 |
| 1 | 1 | 0 | 0 | 0 |
| 2 | 0 | 1 | 0 | 0 |

At any miss of a seven-point optimum, every absent color has
at least two disjoint witnesses. For a weight star outside the
miss there are three. Against two majorities the miss uses one
point of each triple and the spare, so either majority can use
both remaining points of its triple and either remaining point
of the other. In the centered case the miss uses one majority
point and two leaves. For the majority use its other two points
and either remaining point. For the centered color take the
center, remaining leaf and either unused majority point.

This rules out the last two lines. At a $B$ or $V$ row the lower
palette contains a color absent from the default, since its
loss is smaller and neither palette exceeds demand. At $V$ the
four-edge star forbids any disjoint witness in the defaults.
At $B$ the only possible witnesses are $G$ defaults as above,
and there is only one.

In the second and third lines switch any intersecting collection
of $V$ rows to the lower palette. This preserves intersection,
and each switch saves one. With two $V$ rows, switching one
attains equality but leaves the other as a miss needing two
disjoint witnesses in the single switched row. With seven $V$
rows at most three can be switched together. Their disjointness
graph cannot be bipartite, as a part would have size at least
four. It must therefore be a seven-cycle. Indeed an odd cycle
of length $2m+1$ requires $m\ge3$, since every two steps change
at most one point and $2m$ steps join disjoint triples. A chord
would give a shorter odd cycle. Switch three independent rows
on this cycle, attaining equality. Each of the four remaining
misses needs two neighbors among the switched rows, but the
three switched vertices have only six incident edges altogether.

Only the first line survives. Every default palette now occurs
on at least eight edges and together they give an optimum on $U$.
At any exceptional edge a color absent from the default has a
disjoint witness by maximality. This witness still occurs with
a disjoint partner because only seven edges meet the exceptional
edge. Thus a palette can only have lost memberships. There was
no excess over demand in the copied optimum, so exactly two
memberships were removed.

Finally, the [matching through the neighboring layer](Five-Partners.md#recovering-the-coloring)
has at least three disjoint witnesses for every required
obstruction. Two removals leave at least one. Every repair of
the original 90 misses still costs a distinct loss on the
neighboring layer.
