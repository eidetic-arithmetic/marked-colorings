# Detecting the opposite preserving swaps

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Result

Use the exterior and [active swap conditions](Triple-Shapes.md#the-reduction)
with at most 89 misses. They concern only active sites.
Among the [nine nontrivial positive candidates at 421](Four-Shapes.md#the-reduction)
only the following can remain after the opposite-site test.

| Four-class family | Pair family |
|---|---|
| $15,23$ | $3$ |
| $15$ | $3,5$ |
| $15$ | $3,6,12$ |

In particular, either just two four-classes occur or the
four-class is fixed. As in the preceding reduction, the
singleton must be fixed.

At type $331$ the [last two varying-triple shapes](Triple-Exterior-Cases.md#the-result)
reduce further to **just two choices in one triple and
one choice in each other class**. The same test excludes
two singleton choices.

## A single bit for several representative triples

At any active $D$ take exterior representatives $T$,
one of each color. Write $B$ outside $D\cup T$. For
$y\in D$ and $t\in T$ of color $i$ we have the equivalence
$$
     B+y\text{ has color }i
        \quad\Longleftrightarrow\quad
     D-y+t\text{ is obtained by a preserving swap}.
$$
Indeed the color forces activity using the two remaining
representatives. These retain their colors, so the
[two alternatives](Active-Only-Swaps.md#two-alternatives-for-an-active-exchange)
force class preservation. The reverse implication follows
from the labeled cross pairs. Thus the tests on the left
for **every choice of the other two representatives** use
a single swap indicator.

## The finite test

Use [the generator](opposite_swaps.py). A shape is specified
by its three exterior families on disjoint supports. For
every product member $C$ and every representative triple
mark the corresponding $B+t$ with the three colors.
Set $B+x$ to its class color when $x\in C$ swaps to the
corresponding representative in the product, and require
a miss otherwise, using the equivalence above. Also require
the members themselves to be missed.

Use one of four values on each site, a miss or one of the
three colors. Exclude disjoint sites of the same nonzero
color and allow at most 89 misses after including all
forced sites.

For each forced opposite miss $D=B+x$ use the exterior
encoding of the [triple cases](Triple-Exterior-Cases.md#proof).
Specifically, activity is forced by any rainbow triangle
and implies an assignment of a missing color at every
vertex. Incident labels must avoid that color and unequal
assignments require a labeled pair. Every appearance of
$D$ as $B+x$ forces the colors of the three representatives
in case of activity, by the actual colored sets $B+t$.
Any fully labeled triangle with three distinct such prescribed
colors forces activity, since incident labels avoid their
prescribed colors even at an inactive $D$. At active $D$
enforce the displayed equivalence on each compatible
representative triple, using one variable for each ordered
exchange $(y,t)$. Also require the resulting site to be missed
when the swap variable is true.

Outside the forced sites forbid rainbow triangles at
exchanges from $C$ to a class of size one or two.
Indeed if active such an exchange would preserve classes,
since the other two classes occupy at least five positions
and the new two classes at least two, with just six available
positions for disjoint supports. This would put the new
site inside the product.

Finally impose [lexicographic comparisons](Triple-Exterior-Cases.md#proof)
on the word consisting of the opposite activity indicators
followed by the miss indicators of sites just one exchange
from the product and outside the forced list. Use every
transposition preserving the three exterior families.

## Replay

Cases 1 through 6 are in the order of the table of
[four-classes](Four-Shapes.md#the-reduction).
Case 11 has triples $13,14$, a fixed second triple, and
two singleton choices. The cases left open are encoded at
positions 7 through 10 and have no role in this proof.
CaDiCaL and the independent [ordered RUP checker](square_rup.cpp)
give the following certified contradictions.

| Case | Variables | Clauses | Inferences |
|---:|---:|---:|---:|
| 1 | 11469 | 307622 | 24000 |
| 2 | 11038 | 300115 | 19440 |
| 3 | 11602 | 260646 | 16971 |
| 4 | 11273 | 328881 | 24914 |
| 5 | 10526 | 330616 | 17367 |
| 6 | 10972 | 306924 | 16380 |
| 11 | 11006 | 187088 | 128817 |

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B opposite_swaps.py --checker /tmp/square_rup
leancap-run python3 -B opposite_swaps.py --checker /tmp/square_rup --start 11 --stop 11
~~~
