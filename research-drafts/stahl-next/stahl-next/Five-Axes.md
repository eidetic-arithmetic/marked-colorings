# A minimum cube using five coordinates

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

If a partial proper three-coloring of the five-sets of twelve
points admits complementary cube palettes using at most five
coordinates at **one** minimizing matching, then **at least 90
sites are missed**. Consequently a counterexample to the
ordinary bound of 90 would require **all six coordinates in
every choice of palettes at every minimizing matching**.
The [known example with 90 misses](Four-Walks.md#why-the-known-example-needs-six-coordinates)
itself uses all six. This theorem leaves the six-coordinate
case open.

## From five coordinates to 23 patterns

Partially color the five-sets of twelve points with three colors,
properly on disjoint sites. Suppose at most 89 sites are missed,
and some matching minimizing the number of retained misses admits
[complementary palettes](Cube-Extension.md#cube-palettes) depending
on only five of the six bits. Permute the pairs so the ignored bit
is the highest one. Then, up to flips, permutations of the first
five pairs and permutations of colors, the first 32 labels must
belong to the [list of 23](five_remaining.txt). Repeat them twice
to label the cube, in the [cyclic convention](Cube-Extension.md#listing-the-palettes).
All five coordinates must be essential by the
[four-coordinate theorem](Four-Walks.md#the-theorem). The list
is a necessary condition only.

## Counting forced misses

By the [cutoff at twenty](Simultaneous-Pairings.md#a-cutoff-at-twenty)
the chosen matching retains at most 20 misses. Let $b$ be the
number of five-cube vertices with an empty palette and $c$ the
number of five-cube edges with disjoint endpoint palettes.
Exactly $2c+b$ misses are forced. Each base edge has two lifts,
and the edge in the sixth direction is forced precisely at an
empty palette.

With three or more empty palettes even the edges incident to
three of them give $2(15-3)+3>20$. With two, replace one by
a singleton and its opposite by the complementary doubleton.
Over the three choices each nonempty neighbor contributes at
least one to the sum of the gains in covered base edges by the
[empty-palette calculation](Cube-Extension.md#listing-the-palettes).
There are at least four such neighbors. Some choice saves at
least two base edges, hence at least five in $2c+b$.
The one-empty enumeration below has minimum 19. Thus two empty
palettes are also impossible.

### A graph on sixteen vertices

Represent each opposite pair of the five-cube by its even
vertex. Two representatives differing in four bits contribute
two base edges between their pairs. For palettes $A,B$ on the
representatives their contribution to $c$ is

$$
             [A\subseteq B]+[B\subseteq A].
$$

Indeed the edges are from $A$ to $B^c$ and from $B$ to $A^c$.
The resulting graph has degree five. With no empty palette
choose a vertex of least incident cost. This cost is at most
one since the sum of incident costs is $2c\le20$ on sixteen
vertices. Translate the chosen vertex to zero. An even
translation preserves representatives, and translation by
the all-ones mask complements all labels on representatives.
Together with the color permutations this acts on proper
labels by $j\mapsto\pm j+a$ modulo six. Normalize the root
to label zero. In the one-empty case put the empty vertex at
zero instead, and use only the transformations with even $a$
on proper labels, without restricting the incident cost.

The five neighbors of the root are the masks with just one
bit missing. Sort their labels using coordinate permutations.
The remaining ten vertices are two-bit masks. Each sees the
two neighbors named by its bits and the three disjoint two-bit
masks. Fill these ten vertices in lexicographic order of the
pairs of bit indices. Add to the cost so far the sum over
unassigned vertices of the least possible cost to already
assigned neighbors, a lower bound since all costs are
nonnegative. Prune above $\lfloor(20-b)/2\rfloor$.

On completion minimize the tuple of root cost, sorted
neighbor labels and ten remaining labels under the stated
symmetries, trying every tied permutation. The following
table counts completed trials before this last test, then
orbits by actual number of essential coordinates.

| Forced | Trials | Two | Three | Four | Five | Five after packing |
|---:|---:|---:|---:|---:|---:|---:|
|12|128|0|0|2|6|6|
|14|4,050|0|0|0|53|53|
|16|51,466|1|2|14|585|326|
|18|273,092|0|0|0|2,533|373|
|19|36|0|0|0|8|0|
|20|984,602|0|0|29|8,965|134|

The last two orbit columns before packing agree with the
[earlier count](Four-Axes.md#counting-the-patterns) at four
and give 12,150 at five, including eight with an empty palette.

## Extension tests

Use the [packing and switch tests](Eighteen-On-Cube.md#excluding-every-extension)
with total budget 89 and cube budget 20. Try the initial order
only. At any unproved node or a 76th call keep the entire
original assignment. This gives 63,617 calls and leaves 892
assignments. Further missed cube sites are allowed throughout.

For these assignments use 848 [integer price tables](five_prices.txt.xz)
with the [same sitewise minimum](Cube-Prices.md#averaging-before-using-the-restrictions).
The fixed coordinate mask is 31. Each type has size one or two,
since only the last pair can flip. In addition to pair and
matching inequalities, a line `T t` adds $t(m_M-20)$ to the right
hand side, valid by the cutoff. Thus it adds $t$ to the price
of a miss at each cube site and costs a constant $20t$.
The checker multiplies through by eight, so every price and
every comparison uses integers. With at most 5,000 terms of
weight at most $10^7$ per table and 792 sites, signed 64-bit
integers suffice. Testing each assignment against every table
until one excludes it leaves 23 assignments.

## Replay

Run here with assertions enabled. The [enumerator](five_axes.cpp)
uses the [packing code](cube_extension.cpp) and the
[price reader](cube_prices.hpp). Omitting the filename prints
the 892 assignments before the last test. For the full test use

~~~sh
xz -dc five_prices.txt.xz > /tmp/five-prices.txt
g++ -std=c++17 -O3 -march=native -Wall -Wextra five_axes.cpp -o /tmp/five-axes
leancap-run /tmp/five-axes /tmp/five-prices.txt > /tmp/five-left.txt
cmp /tmp/five-left.txt five_remaining.txt
~~~

The prices were found by minimizing misses over fractional
site assignments subject to pair inequalities and the cutoff,
adding violated matching comparisons in batches. Round the dual
multipliers at scale 100, 1,000 or 100,000 and retain a table
only when the integer lower bound exceeds 89 times its scale.
The replay requires no optimization software.

## Closing the 23 cases

The [integer certificates](five_walks.txt) now exclude all
23 strings in [the list](five_remaining.txt). Use the
[walk and matching inequality](Three-Axes.md#a-certificate-for-fixed-palettes-in-any-number-of-directions)
with all five coordinates fixed. Vertices of a walk are
site-color events. Consecutive events exclude one another,
including the last and first. A closed walk of length $r$
therefore has at most $\lfloor r/2\rfloor$ true events counted
with multiplicity. Matching comparisons charge a nonnegative
multiple of $m_M-m_N\le0$. Average over the flip of pair five
(numbered from zero). Minimize the resulting coefficients
at each site over the allowed colors and a miss.

Every header gives the scale $D$ and resulting bound $T$ in
$DL\ge T$. The least ratio is for `05540004044412230554111313331223`,
where $40000L\ge3560574>89\cdot40000$. Across all 23 tables
there are 942 matching comparisons, 17,421 pair conflicts and
1,933 odd walks, with maximum length 29. No split by a
site's actual color is needed.

For discovery, average also over all permutations, end flips
and color changes preserving the given string. In the fractional
solution let $x_u$ be the value of event $u$. Give a conflict
edge $uv$ length $1-x_u-x_v$. A violated odd walk has length
below one in this metric. Find it as a shortest path between
opposite parities of the same event in the graph with a parity
bit toggled at every edge. Add these walks and violated matching
comparisons, then round the dual multipliers and expand the
extra symmetries. Their use is confined to discovery.

After the [classification replay](#replay) run
`leancap-run python3 -B five_walks.py`. The [checker](five_walks.py)
uses [the original integer verifier](axis_walks.py) and checks
equality of the certified and remaining sets. All 23 strict
inequalities passed.
