# Every minimizing pair outside two points

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Equality and the price of a third color

Use the [three layers outside a pair](Pair-Frontier.md#theorem).
They consist of the five-sets on ten ordinary points $V$ and the
extensions of four-sets on $V$ by $a$ or $b$. Red and blue are
intersecting families, possibly overlapping. Suppose they miss
exactly **195** sites in these three layers.

Up to interchanging the colors, there are a triple $T\subset V$
and a point $x\in V-T$ with the following properties.

* On each extension layer, red takes exactly the four-sets using
  at least two points of $T$. Blue takes exactly those using
  $x$ and at most one point of $T$.
* On the ordinary layer red can take only sites using at least
  two points of $T$. Blue can take only sites avoiding $T$ or
  using $x$ and at most two points of $T$. Every eligible site
  is covered. Where both colors qualify either or both can be
  used independently.

Conversely these rules give equality. **Even allowing the fourth
layer, and adding any third intersecting family, at least 105
sites are missed in total.** This bound is sharp under the
two-color equality hypothesis.

In particular, consider a partial proper three-coloring missing
$m\le89$ sites. For **every** pair $ab$ and every color let $t$
count the sites of that color outside the fourth layer, and
$m_{ab}$ all misses containing both points. Then
$$
                      t\ \ge\ 196-m+m_{ab}\ \ge\ 107+m_{ab}.
$$
Indeed the other two colors must miss at least 196 sites in the
three layers. This needs no assumption of a transversal pair.
It applies to the sites exclusive to the chosen color even if
one starts with overlapping families.

## The shifted calculation

By the [frontier theorem](Pair-Frontier.md#consequences-for-three-colors)
the misses on the three layers are $45,75,75$. Apply opposite
shifts to red and blue within $V$ alone until both are shifted.
Every move preserves these numbers. A gain in any layer would
violate the minimum, and losses are impossible in each individual
two-site fiber of the move.

Here are two templates for the extension layers. In each, designate
one color to play red in the theorem. Take $T$ to be its first
three ordinary points and $x$ the first ordinary point in the
opposite order. Use exactly the extension rules of the theorem.

The [checker](pair_inverse.cpp) shows that the shifted extension
families must be contained in one of these two templates.
For each template use the [shift graph](Seven-Point-Traces.md#a-graph-for-an-arbitrary-two-color-residual-problem)
and keep the six surviving extension vertices outside the
template having no other such descendant. If a shifted pair
violates a template then it contains one of its six listed
vertices. Every member has all its descendants in its color.

Test the $6\cdot6$ choices of one such vertex from each list.
If both occur, all their descendants occur, covering $c$ distinct
sites, with an overlap counted once. Delete both copies of these
sites and all same-color conflicts of the two chosen vertices.
The other covered sites would give an independent set of size
at least $477-c$ in the remaining graph, since $672-195=477$.
The [branching proof](Seven-Point-Traces.md#branching-by-whole-families-of-shifts)
still applies. The initial deletions preserve its invariant,
since both copies of any covered site are deleted together and
same-color conflicts remove all ancestors as well. The check
excludes every such independent set.

With GCC and assertions enabled run

```sh
leancap-run g++ -std=c++17 -O3 -march=native pair_inverse.cpp -o /tmp/pair_inverse
leancap-run /tmp/pair_inverse
```

The replay gives `pairs 36, nodes 660`.

Each extension template contains exactly 135 sites per layer,
70 red and 65 blue, with no overlap. The number of covered sites
per layer is also 135, so containment implies equality.

## What the extension layers force

Whenever the extension layers have the stated form, the ordinary
rules follow. Write $O=V-(T\cup\{x\})$, of size six. An ordinary
site with at most one point of $T$ has a disjoint red
extension and hence cannot be red. An ordinary site avoiding $x$ and using at
least one point of $T$ has a disjoint blue extension. Indeed
among its five complementary ordinary points are $x$ and at
least two points of $O$, so four can be selected with at most
one point of $T$ and including $x$.

Thus the $3\binom64=45$ ordinary sites using one point of $T$ and
four of $O$ are all missed. Every other ordinary site is covered.
In particular all ordinary sites avoiding $T$ are blue, so no
blue site can contain the whole triple. This proves the asserted
necessity. Conversely red always intersects. Blue sites through
$x$ meet one another, and every blue site contains at least three
points of the seven-set $V-T$, hence meets every ordinary five-set
there. This proves sufficiency, including all choices on overlaps.

## Reversing a shift

Induct backwards from the shifted templates. At any step it
suffices to recover the extension rules up to a permutation of
ordinary points, since the ordinary rules then follow again.
For a transposition, a color with zero or two sites on a two-site
fiber is unchanged on it. On a fiber with a single site, delete
the transposed point to obtain its trace. **Disjoint traces of
the same color must choose the same transposed point before the
move.** Otherwise their sites were disjoint. Also if red and blue
each have a singleton on a fiber and cover different sites
after the move, they must have covered different sites before
it, by equality of coverage on that fiber.

First suppose the transposition exchanges $t\in T$ with $y\notin T$.
The red singleton traces on the extension layers are
$$
               \{\ell,e\}\cup P,\qquad
 \ell\in\{a,b\},\quad e\in T-\{t\},\quad
 P\in\binom{V-(T\cup\{y\})}{2}.
$$
The two choices of $\ell$ at fixed $e,P$ are tied by a disjoint
ordinary red singleton trace. Use the other point $e'$ of
$T-\{t\}$ and three points of $V-(T\cup\{y,x\}\cup P)$.
There are at least three such points. With $t$ this ordinary
site must be red, since it avoids $x$ and uses two points of
$T$. With $y$ it cannot be red.

Now all the red extension choices are tied together. After
identifying the two layers at fixed $e,P$, one can join opposite
choices of $e$ whenever the two pairs $P$ are disjoint, by taking
opposite layers. Any two pairs in the same $e$ class have a
common disjoint pair in the underlying six-set and hence are
connected through the other class. By transposing the two points
globally if necessary in the predecessor, arrange that red on
the extension layers has the same form as after the shift.

* If $y\ne x$, the blue extension singleton traces use the
  extension point, $x$, a point of $T-\{t\}$ and a point of
  $O-\{y\}$. In each fiber red has the other site. Thus the
  blue choice is forced by the aligned red one.
* If $y=x$, the blue extension singleton traces use the extension
  point and a triple on $O\cup(T-\{t\})$ with at most one point
  of $T$. Those with one are again forced by red. A triple
  entirely in $O$ has a disjoint triple with one point of $T$
  and two points of $O$. Use the opposite extension layer to
  see that its blue choice is forced as well.

The remaining nontrivial case exchanges $x$ and $y\in O$.
Red on the extension layers is unchanged. The blue extension
singleton traces use the extension point and a triple with at
most one point of $T$ on $T\cup(O-\{y\})$. Their disjointness
graph is connected. For triples with one point of $T$, a step
changes that point, moves the pair in $O-\{y\}$ to a disjoint
pair, and changes the extension point. On the first coordinate
the triangle is connected with an odd cycle. On the second the
graph of disjoint pairs on five points has the same two
properties. Intersecting pairs have a common disjoint pair, and
$12,34,15,23,45$ give an odd cycle. In each graph any two
vertices can be joined by walks of every sufficiently large
length, by visiting an odd cycle to adjust parity and adding
backtracks. Take a common length with the parity required by
the extension points. Finally any triple entirely in
$O-\{y\}$ has a neighbor using the complementary pair there,
a point of $T$ and the other extension point. This proves
connectivity and hence a single blue choice throughout. Relabel
$x,y$ if needed.

All transpositions within $T$ or within $O$ preserve the two
extension templates without any singleton fibers there. This
completes the induction.

## A matching of 105 disjoint pairs

Neither red nor blue can take a fourth-layer site $ab+J$ with
$J$ consisting of one point of $T$ and two of $O$. It has a
disjoint ordinary red site using the other two points of $T$
and three available points of $O$. It also has a disjoint
ordinary blue site consisting of $x$ and the four available
points of $O$.

Fix a three-cycle on $T$. Match each ordinary miss, using one
point of $T$ and four of $O$, to the fourth-layer site using
the next triple point and the complementary pair of $O$.
These give 45 disjointness edges. In addition match each missed
$a$ extension using one point of $T$ and three of $O$ to the
$b$ extension using the next triple point and the complementary
three points of $O$. These give 60 more edges. All 210 endpoints
are distinct and unavailable to red and blue. Every edge costs
at least one miss even with a third intersecting family.

For equality use the two-color construction on the three layers
and let green take the entire fourth layer, all 75 missed $a$
extensions and the 15 missed $b$ extensions using four points
of $O$. The latter meet the selected $a$ extensions since
$4+3>6$. This leaves precisely 105 misses.
