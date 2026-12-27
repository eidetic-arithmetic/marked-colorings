# Every equality pair at eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The classification

Two intersecting five-families covering **362** sites on eleven
points have the following form, up to interchange. Split the
ground into a five-set $T$ and a six-set $U$.

* Red takes the strict majority on $T$.
* Blue takes every site with at most one point of $T$. In addition,
  on each complementary pair of triples of $U$, choose exactly
  one triple, independently. Take every extension of a chosen
  triple by two points of $T$.

Both classes are maximal, disjoint as lists of sites, and have
size 181. Conversely these conditions give equality. In particular
choosing all triples through one fixed point is allowed, as is
choosing all triples avoiding that point.

There are two consequences for a strict improvement on **90**
at twelve points with three unmarked colors.

* [Off every point](#one-separate-obstruction-per-repaired-site),
  each pair covers at most 361 sites. If $h$ misses are through
  that point, each color must have at least $12+h$ members
  avoiding it.
* [At any transversal pair](#twelve-doubles-are-necessary)
  of any color, at least 12 four-sets extend in that color
  at **both** points.

## Finding the majority and reversing the shifts

Apply [opposite shifts and completion](Opposite-Shifts.md#opposite-shifts).
Run `leancap-run python3 -B eleven_inverse.py`. The [checker](eleven_inverse.py)
uses the same 37,145 ideals on ten points and tests the same
2,202,305 pairs as the two-family bound. On each of the six
winning pairs up to reversal both classes have size 181,
are disjoint, and one is a five-point majority. The other
ordering of the two ideals is equivalent by reversing the
point labels and interchanging the colors.

As in the [nine-point inverse](Nine-Inverse.md#starting-with-the-shifted-pair),
the sum of the sizes started at least 362 and can only increase
in the procedure. So the original pair is disjoint, there was no
enlargement, and both classes are maximal.

Track the majority class back through the transpositions. Only a
swap of an inside with an outside point has a nonempty list of
single occurrences. Deleting the swapped point from such a site
leaves a pair on the four remaining inside points together with
a pair on the five remaining outside points. The disjointness
graph on these traces has **three** components, one per
complementary pair of inside pairs. Each component is connected
because disjointness on the outside pairs gives a connected graph
with an odd cycle, so a walk can be chosen with either parity.
As in the nine-point inverse, before the shift the chosen index
was constant on each component.

To join the components we need the other color. First, whenever
red is a majority it forces the displayed form of blue. At most
81 blue sites use fewer than two points of $T$. For each
complementary pair of triples on $U$ we have two lists of pairs
on $T$ which must cross-intersect. Their total size is at most
ten. Indeed disjointness between two copies of the pairs on
five points is a regular bipartite graph. This graph is connected
by the parity argument above. A proper nonempty subset on one
side therefore has strictly more neighbors on the other, by
counting edges and using connectedness in case of equality.
Thus for total ten one side is full and the other empty.
Size 181 requires the 81 sites and all ten full sides.
Conversely the resulting blue family is intersecting since
the chosen triples meet each other and the larger ordinary parts
meet all triples.

Write $t\in T,u\in U$ for the transposed points. If no chosen
triple contains $u$, blue is the majority on $U\setminus\{u\}$,
which contains neither transposed point. It is unchanged before
the shift. Thus there is still a majority, possibly in the other
color.

Otherwise take a chosen triple $u+Q$ and let
$S=U\setminus(\{u\}\cup Q)$. In blue the following traces all
have a single occurrence, using $u$ after shifting.
$$
  P+Q\quad(P\text{ a pair in }T\setminus\{t\}),\qquad
  p+S\quad(p\in T\setminus\{t\}).
$$
For the second kind the other occurrence is absent precisely
because $S$ was not chosen. The trace $p+S$ meets none of
$P+Q$ for which $p\notin P$. Any two pairs sharing one point
omit a common fourth point, so these traces connect all six
pairs. Before the shift their blue index was therefore constant.
At every $P+Q$ the red index must be the other one, by
disjointness of the two families as lists. This joins the three
red components and red is still a majority, up to the swap.

This proves by induction that at least one color was a majority
before every shift. It proves the classification.

## One separate obstruction per repaired site

A miss has the form $E=P+S$ with $P$ a pair of $T$ and $S$
an unchosen triple of $U$. Inside its complement there are
exactly nine four-sets $A$ such that each color has a member
disjoint from $A$. These are the choices of two of the remaining
three points on each side. Indeed red can then take its
remaining three points in $T$, and blue the remaining four in
$U$. Taking three points of $T$ would meet every red site.
Taking three points of $U$ would use the chosen triple opposite
$S$ and hence meet every blue site.

Match the ten $P$ to distinct disjoint pairs on $T$, by Hall's
theorem on a regular bipartite graph. Match the ten chosen
triples on $U$ to distinct pairs inside them by the
[nine-point shadow calculation](Nine-Inverse.md#a-distinct-obstruction-for-every-miss).
Combining the matchings gives an injection from the 100 missed
$E$ to the indicated four-sets $A$, disjoint from their sites.

Restore a twelfth point $z$. Any third intersecting family
covering $E$ cannot cover $z+A$. The first two colors are
already excluded there. Thus the total loss remains at least
100. Consequently in a strict improvement every pair covers
at most 361 sites off each point. With $h$ misses through the
point at least $462-361-(89-h)=12+h$ must then be paid by the
third family alone off it.

## Twelve doubles are necessary

Fix a green transversal pair $a,b$. On the ten other points $V$
keep the red and blue sites. Add a fresh point $z$ and at each
four-set $A$ give $z+A$ any color available there, meaning no
old member of that color avoids $A$. If $Z$ consists of the
four-sets admitting neither color and $h$ counts old misses,
this auxiliary coloring has $h+|Z|\ge100$ losses. On the original
ground the loss is at least
$$
              h+|Z|-|Z\cap D|,
$$
where $D$ consists of the doubles in green. This is the
[earlier double count](Four-Roles.md#a-pair-inside-the-doubles-at-twelve-points).

A strict improvement therefore requires $|D|\ge12$ unless the
auxiliary pair is an equality pair. In fact, that possibility
itself forces at least 90 original misses with **any** number of
doubles.

Suppose then $h+|Z|=100$. Availability at an auxiliary extension
is exactly its membership in the classified families by maximality,
since adding an extension cannot conflict with other extensions.
Take red to be the majority on $T$.

### The added point belongs to the majority block

If $z\in T$, every member of $Z$ is $i+S$ with
$i\in T\setminus\{z\}$ and $S$ an unchosen triple of $U$.
There are 40 of these. Their two original copies use only green.
A four-set using two points of $T\setminus\{z\}$ and two of $U$
admits only red in the auxiliary problem, so its original
copies can use only red and green.

There are 40 vertex-disjoint paths of length three linking the
$a$ copies of $Z$ to the $b$ copies through those two-two sites.
Each step uses a disjoint four-set and switches the copy index.
Each path must lose a site since the two ends can only be green.
This gives at least $h+40=100$ misses.

To construct the paths label the four remaining majority points
cyclically modulo four and take the paths of first coordinates
$$
 i,\quad \{i+1,i+2\},\quad \{i,i+3\},\quad i+1.
$$
For the other coordinates match each unchosen $S$ to a distinct
pair in $U\setminus S$, as above. Let $J$ consist of these ten
pairs. Match $J$ bijectively to itself by disjointness, then
undo the first matching. Use the two coordinate paths together
for each starting $i,S$. Injectivity at every step and the copy
indices give vertex-disjointness.

For the matching of $J$, let $N$ denote neighborhood by
disjointness on $J$. A Hall violation $|N(L)|<|L|$ would give
one on the intersecting subfamily $I=L\setminus N(L)$ since
$N(I)\subseteq N(L)\setminus L$. A singleton has six disjoint
pairs among all 15 and at least one in $J$. Two intersecting
pairs have nine neighbors in union, leaving at least four in
$J$. A larger intersecting family has at most five members, and
at size five it is the full star. Its ten neighbors leave at
least five in $J$. Thus there is no violation.

### The added point belongs to the six-set

If $z\in U$, write $Y=U\setminus\{z\}$. Here
$$
 Z=\binom T2\times L,\qquad
 L=\{Q\in\tbinom Y2:Q+z\text{ was not chosen}\}.
$$
On the whole product of pairs from $T,Y$ the original copies
can use only green and blue, and on $Z$ only green.
Match the ten pairs on $T$ bijectively to disjoint pairs on
$T$. At each matched pair $P,P'$ take all copies $a+P+Q$ and
$b+P'+Q$ indexed by pairs $Q$ of $Y$. The following lemma gives
at least $|L|-1$ losses. Summing gives at least
$h+10|L|-10=90$.

**Petersen graph lemma.** Use two copies of the pairs on five
points. Join disjoint pairs across the copies. Partially color
properly with green and blue, allowing only green at both copies
of each pair in $L$. At least $|L|-1$ vertices are missed.

Let $R,B$ be the green and blue positions on the left and use
$N$ for disjointness neighborhood on the ten pairs. The loss is
at least
$$
 10-|R|-|B|+|L\cap N(R)|+|B\cap N(R)\cap N(B)|.
$$
Indeed $B$ misses $L$, and the last two terms count forced
right-side misses. Using $|L\setminus N(R)|\le
10-|N(R)|-|B\setminus N(R)|$, the displayed expression is at
least $|L|+|N(R)|-|R|-|I|$, where
$I=(B\cap N(R))\setminus N(B)$ is intersecting and avoids $R$.

We check $|N(R)|-|R|\ge|I|-1$. The case $R=\varnothing$ is
immediate. For $|R|=1$ there are three neighbors and $|I|\le3$.
At sizes two and three there are at least five and six neighbors
respectively, as each pair of vertices has at most one common
neighbor. Also $|I|\le4$. At size four there are at least six
neighbors by the same comparison. Equality requires every two
members of $R$ to have a common neighbor and hence intersect.
Then $R$ is the full star and its neighborhood, the pairs on
four points, has no intersecting subfamily larger than three.

For $|R|\ge5$ at most two vertices lie outside $N(R)$, since
three would together have six neighbors avoiding $R$. If there
are two, they have at least five neighbors avoiding $R$, so
$|R|=5$ and $|I|\le4$ suffices. Otherwise use
$|I|\le10-|R|$. This proves the lemma.
