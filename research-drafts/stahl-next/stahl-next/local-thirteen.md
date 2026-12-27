# Two marks at thirteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A local alternative with arbitrarily many colors

In any coloring of the five-sets of eleven points in which disjoint
sets have different colors, at least one of these occurs.

1. Some eight points see at least four colors.
2. Two seven-point sets with union the entire ground see at least
   three colors **in common**.

Here a set sees a color if it contains a five-set of that color. The
second outcome couples two local palettes even when neither is large.

**Marked consequence.** On thirteen points with nonnegative integral
weights supported on at most two points, the price of $1+e(S)$ is
$5+W$, where $W$ is their sum. The upper bound is ordinary coloring
plus stars. For the lower bound designate two points $x,y$ carrying
all the weight, allowing zeros. Suppose $4+W$ names suffice. Choose
one name on each five-set of the eleven other points. Eight points
see at most three names since the complementary five-set needs $1+W$.
For two seven-point sets as in outcome 2, take their four-point
complements within the eleven and extend one by $x$ and one by $y$.
These disjoint sets both avoid the common names, leaving at most
$1+W$ to meet joint demand $2+W$. This proves the consequence.

## Why a finite palette suffices

Suppose outcome 1 fails. For a color used $g$ times, $1\le g\le210$
by Erdős–Ko–Rado. Complement those five-sets to six-sets. Their
three-shadow records exactly the complements of the eight-point sets
seeing this color. Write $s(g)$ for the Kruskal–Katona lower bound
on the size of this shadow. For $1\le g\le210$,
$$15s(g)-7g\ge293.$$
This small calculation is in `shadow` in [local_thirteen.py](local_thirteen.py).
It expands $g$ greedily in binomial coefficients starting at bottom
index six, then reduces each bottom index by three, discarding negative
indices. Thus the number of used colors is at most
$$
 \left\lfloor\frac{15\cdot3\binom{11}8-7\binom{11}5}{293}\right\rfloor=14.
$$
No minimality of the coloring or bound on the original supply of
names is needed.

## Proof of the alternative

Use the [odd winding theorem](winding.md#odd-order) to find a rainbow
Johnson triangle. Either some six-set sees three colors, or every
six-set sees at most two. A Johnson triangle either fits in a six-set
or consists of three extensions of a common four-set. Indeed, relative
to one vertex of the triangle the other two exchanges have the same
incoming point or the same outgoing point.

Use points 0 through 10 and colors 0 through 13. Relabel as follows.

* **Top.** Three five-sets obtained from $012345$ by omitting 3, 4, 5
  respectively have colors 0, 1, 2. The five-set $6789\,10$ is
  disjoint from all three and has color 3.
* **Star.** Every six-set sees at most two colors. The extensions of
  $0123$ by 4, 5, 6 have colors 0, 1, 2 respectively.

A Johnson ball (a vertex and its neighbors) sees at most three colors.
Otherwise its center and three neighbors of distinct other colors
would witness outcome 1, since their union has size at most eight.

The remaining finite argument uses [two certificates](local-certificates/).
Run `python3 -B local_thirteen.py` here. Both branches derive the empty
clause. The input and derived clause counts are respectively 23803 and
1443 for the top, 38901 and 2998 for the star.

## Certificate specification

A variable means that a row sees a color. For row $i$ and color $c$
both numbered from zero its positive literal is $14i+c+1$. Rows in
order are single five-sets, eight-sets, six-sets (star only), Johnson
balls indexed by center, then seven-sets. Within each group order
the indexing subsets lexicographically as increasing tuples. A row
observes all five-sets contained in its indexing set, or in the ball
for a ball row.

Each input is a symmetry unit above, a requirement that a single
five-set see some color, a prohibition of the same color at disjoint
five-sets, an implication from a five-set to a row observing it, a
prohibition of more colors than a row's bound, or a prohibition of a
common triple as in outcome 2. The bounds are one at a single five-set,
two at a star-branch six-set, and three otherwise. The checker validates
each input directly. Only a subset of the valid constraints is needed.

The files are gzip-compressed text. Each line gives signed literals
terminated by zero, then optionally one-based earlier line numbers.
With no references the line is an input. Otherwise set all the given
literals false. Each referenced clause except the last must force
one new literal, and the last must be false. Hence every line follows
from earlier inputs. The final line derives the empty clause.

Glucose 4 generated reverse-unit-propagation proofs. Keeping only
the reasons needed for each conflict and tracing back from the empty
clause gave the files here. Replay uses only the Python standard
library and does not rely on the solver or on the trimming procedure.
