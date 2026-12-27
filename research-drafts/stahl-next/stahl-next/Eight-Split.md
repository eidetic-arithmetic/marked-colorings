# A sharp test on eight ordinary and four outside points

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The two-color theorem

Split twelve points into a core $V$ of size eight and an outside
set $D$ of size four. In each of the 35 complementary pairs of
four-sets of $V$, pick either side, independently. Write $K$
for these 35 choices. Test the following 596 five-sets.

* Take all 456 sites with at least two outside points.
* For every $A\in K$ take all four extensions $A+i$ with $i\in D$.

Any two intersecting families, red and blue, miss at least **105**
tested sites. Some choices of sides attain 105.

## Application with three colors

For any third intersecting family, green, let $e$ be its number
of sites using at least two outside points. Let $b$ count the
complementary pairs of core four-sets on which **both** sides
have a green extension. Then the total number of misses satisfies
$$
                              m\ge105-e-b.
$$
Indeed on a pair counted by $b$, each side has only one green
extension and they use the same outside point. In every other
pair pick a side with no green extension. This costs at most
$e+b$ of the 105 two-color misses.

For example, suppose green has intersecting traces on eight
points and no trace of size below three. If at most two triples
occur as traces, at least **93** sites are missed. If every
trace has size at least four, at least **105** are missed.
Use these eight points as the core. Then $b=0$, and each triple
accounts for at most six sites in $e$. In particular a strict
improvement on 90 in the absence of any transversal pair
requires at least three different triple traces on every such
eight-point support, since a trace of size at most two would
itself give a transversal pair.

To see sharpness at 105 use a seven-set in the core for a
green strict majority. Take for red the strict majority on a
disjoint triple, and for blue a star at a further point.
There are $\binom73\cdot3=105$ misses, using three points
of the seven-set, one of the triple and the spare point.
Here $e=b=0$. The 35 sides avoiding the green majority are
exactly the four-sets containing the eighth core point.
With these choices the tested sites are all the nongreen sites,
so the two-color theorem is sharp as well.

## Preserving the common choice of sides

Start with red and blue restricted to the tested sites, using
just one color per covered site. Order the outside points
as $1,2,3,4$ and use [opposite shifts](Opposite-Shifts.md#opposite-shifts)
on them, red towards the beginning and blue towards the end.
This preserves intersection and the disjointness of the two
lists. On each row $A\in K$ the red extensions now form an
initial segment and the blue extensions a final segment.

For $1\le i\le4$ let $X_i$ be the rows with at least $i$ red
extensions, and $Y_i$ those with at least $i$ blue extensions.
Write $x_i=|X_i|$, $y_i=|Y_i|$. Both lists use the **same**
35 possible rows. Hence
$$
                     x_i+y_{5-i}\le35.                      \tag{1}
$$

For $j=2,3$ let $L_j(s)$ be the Kruskal–Katona lower bound on
the $j$-shadow of $s$ four-sets. Let $N_j(X)$ consist of the
$j$-sets of $V$ disjoint from some row in $X$. Taking shadows
of the complements gives $|N_j(X)|\ge L_j(|X|)$. Put
$$
 Z_j(i,k)=
 \max\!\left\{
 L_j\big((x_i+y_k-35)_+\big),\
 L_j(x_i)+L_j(y_k)-\binom8j
 \right\}.
$$
Then $Z_j(i,k)$ bounds $|N_j(X_i)\cap N_j(Y_k)|$ from below.
The first term takes the shadow from the rows in both families.
The second uses the two separate shadow bounds.

Consider a site $C+P$ with $C\subset V$, $P\subset D$ and
$|P|=2$ or 3. Let $i$ be the first point of $D$ outside $P$
in red order, and $k$ the position of the first such point
in blue order. If $C\in N_{|C|}(X_i)$ the site cannot be red,
since the row witnessing this has a red extension by a point
outside $P$. Similarly $N_{|C|}(Y_k)$ forbids blue. As $P$
runs through the six pairs, $(i,k)$ runs once through all
positive pairs with $i+k\le4$. For the four triples it runs
once through $i+k=5$. Counting the resulting mandatory losses
and those on the 35 rows gives
$$
  140-\sum_{i=1}^4(x_i+y_i)
  +\sum_{i+k\le4} Z_3(i,k)
  +\sum_{i+k=5} Z_2(i,k)
  \ \le\ \text{tested misses}.                              \tag{2}
$$
The first term in $Z_2(i,5-i)$ vanishes by (1).

## Shifting the two row families separately

Now shift red and blue oppositely inside $V$. In each color,
on a pair of rows involved in a transposition, the two
extension counts become their maximum and minimum in the
appropriate order. This follows from the nested segments in
$D$, which persist. Thus **all eight counts in (1) and (2)
are unchanged**. The shifted lists may occupy rows outside
$K$. We keep (1) and (2) from before these shifts.

The ordinary four-sets supporting each color separately still
form an intersecting family. Initially this holds because $K$
contains no complementary pair. A shift of the sites induces
the same shift of the nonempty row support of that color, by
the maximum and minimum rule. Therefore any two of its row
sites must meet in $V$ even if they have the same outside point.

## Finite exclusion

The [checker](eight_split.cpp) uses the
[shift graph](Seven-Point-Traces.md#a-graph-for-an-arbitrary-two-color-residual-problem)
on all 736 sites meeting $D$, with parts $V,D$. For two
row sites of the same color, strengthen the conflict test
to disjoint descendants in the core alone, using exactly the
prefix test in $V$. This also applies to a site against itself.
It is valid by the intersection of the shifted row supports.
All same-color conflicts remain nested under taking descendants.

If at most 104 tested sites were missed, the shifted pair
would give a disjoint-list independent set of size at least
$596-104=492$, closed under descendants within each color.
The routine `visit` branches on a surviving row vertex.
If used, take all its surviving descendants, removing them
and their neighbors. Otherwise delete all its ancestors.
All true members already removed in an inclusion are kept
in a separate set. An absent descendant of a surviving vertex
has its opposite copy absent too, by the
[usual deletion invariant](Seven-Point-Traces.md#branching-by-whole-families-of-shifts).
For these branches one only needs to follow the actual
shifted pair. In particular no independent set replacement
is used while the row counts are being decided.

At any node use the kept vertices as lower bounds on each
$x_i,y_i$, and the kept and still active vertices as upper
bounds. Reject a failure of (1). In (2) use the upper bounds
for the quantities being subtracted, capping each sum
$x_i+y_{5-i}$ at 35. Use the lower bounds in the shadow terms,
which are nondecreasing. The recursive function `shadow`
evaluates the binomial expansion for Kruskal–Katona. At
each step take the largest $\binom mt$ fitting the remaining
size at rank $t$, contributing $\binom mj$ at target rank $j$,
then reduce both ranks by one for the remainder.

The remaining graph bound is a checked matching of two
copies, as in [the shared checker](Seven-Point-Traces.md#short-matching-certificates).
If all row decisions have been made, the ordinary unrestricted
independent set test suffices on the remaining vertices.

## Replay

Run with GCC and assertions enabled.

```sh
leancap-run g++ -std=c++17 -O3 -march=native eight_split.cpp -o /tmp/eight_split
leancap-run /tmp/eight_split
```

The replay gave `row nodes 505513, final graph nodes 0`. The row
counts and matching bounds closed every branch before the final
ordinary graph test was needed.
