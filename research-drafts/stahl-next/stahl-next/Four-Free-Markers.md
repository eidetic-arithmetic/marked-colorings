# Four free pairs and a quadratic neighbor

Nick Etz and Jason Gray, with research assistance from OpenAI.

## A local constraint

Take four matching pairs, two other present points $a,a'$ and
two other absent points $b,b'$. On these twelve points give
all six-sets binary colors. Suppose the sixteen choices taking
$a,a'$ and a transversal $x$ of the pairs have checkerboard
colors $\chi(x)$. Write $g(x)$ for the color after the exchange
$a\to b$ and assume this function on the sixteen choices is
quadratic over $\mathbb F_2$.

**Either $g=1+\chi$ on the whole cube, or from one of the
initial sixteen choices there is a monochromatic geodesic of
length five.** This uses no complement rule.

The finite proof [four_free_markers.py](four_free_markers.py)
assumes equality $g=\chi$ at one corner. By renaming points
within pairs take this corner to be $0$ and its color zero.
Use a variable for every color and impose the checkerboard
values at the sixteen starts. On $g$ impose zero sum on
each three-dimensional face, as follows from degree at most
two, and impose $g(0)=0$.

For each start $X$ and each six-set $U$ at distance at most
five, use a variable recording monochromatic reachability on
a geodesic from $X$. Require reachability of $X$, forbid all
sets at distance five, and force reachability of $U$ whenever
it has the starting color and some predecessor is reachable.
The predecessors replace an element of $U-X$ by an element of
$X-U$. Thus actual reachability satisfies the clauses in any
counterexample. The contradiction has 15,692 variables and
146,209 clauses, with 17,413 inferences checked independently
using [ordered reverse unit propagation](square_rup.cpp)
and CaDiCaL 2.1.2.

~~~sh
g++ -O3 -std=c++17 square_rup.cpp -o /tmp/four-marker-rup
leancap-run python3 -B four_free_markers.py --checker /tmp/four-marker-rup
~~~

## Six odd blocks and up to three even blocks

Partition the $2m$ points of an antipodally colored middle
layer into **six odd blocks and at most three even blocks**.
If each count section is quadratic in point indicators,
**there is a one-change geodesic to a complement**.

Assume failure. Use the
[common matching and independence property](More-Even-Blocks.md#an-independence-property-of-the-common-matching)
for two adjacent rounding triples $R,S$ ordered by maximum
matching rank $r_R\le r_S$. Count as $k$ the bad components
in $R$ supported entirely on even blocks. The case of no
bad components is already impossible by the
[rank comparison](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum).

If $k$ is odd, remove all other bad components by the
odd-block repairs. If $k$ is even and there is any other
bad component, remove all but one of the others. In both
situations use [the prefixes](Six-With-Markers.md#obtaining-the-free-pairs)
leaving one independent checkerboard marker per remaining
bad component. Pair and
[remove markers within each even block](More-Even-Blocks.md#removing-two-markers-without-restricting-the-others)
as far as possible, ignoring the possible one extra marker.
At most four remain. Their number is odd, hence one or three.
The [odd-marker theorem](Six-With-Markers.md#the-local-statement)
gives a contradiction.

It remains that all bad components are supported on even
blocks and their number is positive and even. Take **any**
choice of markers and corresponding prefixes in
[criterion (1)](More-Even-Blocks.md#a-criterion-for-many-bad-components).
Select any two markers to retain. Pair off and remove the
rest as far as possible within the even blocks. At most
three others remain, hence zero or two by parity.
If there are just the two selected markers left, the
[four-corner constraint](Two-Bad-Components.md#a-four-corner-constraint)
gives $g'=1+f$ for every row adjacent to $R$ on this square.
With four markers left, the local constraint above gives the
same conclusion on the four-cube. Indeed take the two points
of the specified anchor swap and any other present and absent
anchors. A five-step monochromatic continuation would give
total length $m-2$.

Consequently $g'+f$ on the original marker cube is constant
one on some square in every pair of directions. Being
quadratic, it is affine by the second differences and hence
constant one everywhere. The criterion now gives a strict
rank inequality contradicting $r_R\le r_S$, proving the
theorem.
