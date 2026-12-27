# Only two varying triples can contribute positive excess

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The result

Use the [twelve-shape reduction](Triple-Shapes.md#the-reduction)
under the same hypotheses, including at most 89 misses.
A preserving component of type $331$ in which a triple varies
has nonpositive upper charge unless **exactly two triples**
occur in that factor and the singleton has one or two choices.
The two triples necessarily share two points. No further
hypothesis at inactive sites is needed.

## Proof

We rule out ten shapes by [an explicit formula](triple_exterior_cases.py).
Use the notation $P,U,Z,H,G$ of the
[fixed triple](Triple-Shapes.md#a-fixed-triple).
On all five-sets require exactly one of four values, a miss or
one of three colors. Exclude equal positive colors at disjoint
sets. Specify the product members, all the sites forced missed
by $G$ and the three families of forced colors, exactly as
in that proof. Subtract the number of different forced misses
from 89 and bound the number of misses among the remaining sites
by the residual budget.

For each $D=(P-p)\cup T$ with $T\in G$, use an activity
indicator and require it if any exterior triangle is rainbow.
When active assign each exterior point its missing label.
Require that all incident labels avoid it and that every
pair with different assignments be labeled.

For this $D$ the following vertex assignments are forced in
case of activity. Even without activity the incident labels
avoid the indicated colors.

* At $p$ the color is 2, since $T$ contains a pair in
  the shadow and adjoining $p$ permits the forced site
  with that pair and $P$.
* At each $u\in U$ the color is 3 by the same pair with
  $P-p$ and $u$.
* At any $w\in Z-T$ with $T-t+w\in H$ for some $t\in T$
  the color is 1, witnessed by $(T-t+w)\cup(P-p)$.

Thus a fully labeled triangle using one point from each of
these groups already forces activity. Impose this implication
directly too.

Finally, among exchanges from a product member $C$ replacing
$x$ by its exterior singleton $u$, forbid rainbow triangles
whenever $C-x+u$ lies outside the forced sites. Indeed the
[two alternatives](Active-Only-Swaps.md#two-alternatives-for-an-active-exchange)
would require such an active exchange to preserve the classes.
The two nonswap classes at $C$ use all six remaining positions,
so their supports cannot become disjoint. A preserving swap
would be inside the known product.

At the shapes supported on four points we choose a canonical
ordering. Form a word of activity indicators at $D$ as above
and miss indicators at the sites outside the forced list that
are one exchange from a member. For each single transposition
within $P$, $U$, the intersection of the variable triples,
the rest of their support, or the rest of $Z$, impose that
this word be lexicographically at most its image. These
permutations preserve the shape. A minimum word on an orbit
satisfies all comparisons. In the encoding each prefix bit
is forced when that prefix is equal, and at the following
position forbids a one facing a zero. A satisfying choice
sets the prefix bits to the exact equality indicators.

## Replay

CaDiCaL with the independent
[ordered RUP checker](square_rup.cpp) gives the following
certified contradictions. The numbers on the triples are
[bit values](Triple-Shapes.md#small-supports).

| $L$ | $H$ | Variables | Clauses | Inferences |
|---:|---|---:|---:|---:|
| 1 | $21,26,28$ | 6761 | 73768 | 3047 |
| 1 | $25,26,28$ | 7372 | 75138 | 6477 |
| 2 | $21,26,28$ | 8171 | 80353 | 8172 |
| 2 | $25,26,28$ | 8216 | 81133 | 45542 |
| 2 | $13,22,26,28$ | 7854 | 79557 | 3472 |
| 2 | $22,25,26,28$ | 7854 | 79521 | 5118 |
| 2 | $49,50,52,56$ | 7957 | 80152 | 11272 |
| 1 | $11,13,14$ | 8903 | 80226 | 72536 |
| 1 | $7,11,13,14$ | 9312 | 82560 | 88433 |
| 2 | $11,13,14$ | 9295 | 85194 | 52994 |

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B triple_exterior_cases.py --checker /tmp/square_rup
~~~

The default run covers these ten cases. The two remaining
shapes are encoded as indices 11 and 12, outside the default
proof run.
