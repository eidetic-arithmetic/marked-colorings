# Four exchanges and rank ten on twenty-two points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The price

At every fold $10q-r>0$, $0\le r<10$, and with arbitrary
nonnegative integer point weights of sum $W$, the marked price on
$KG(22,10)$ is
$$
                         22q-2r+W.
$$
More generally on $KG(2k+2,k)$, $k\ge2$, at demand $d+e(S)$,
$1\le d\le k$, the price is $W+2d+2$ if $k\le10$ or at most
**21 points** have positive weight. Combine this with the
[previous ranges](Nine-Routes.md#theorem) when $d>1$.

The idea is to cross four disjoint pairs in any order, but also
to be able to **change the pairing midway**. In an alternating
square, at least one of the two diagonals can be traversed with
no sign change by using points off the square. Count what these
free diagonals make possible in a four-cube, and bound the cost of
its eight faces by a second count that sees the off-square points.
An arbitrary choice of free diagonal everywhere need not satisfy
the second count.

## Two four-step inequalities

Color the $m$-sets of $2m$ points in two colors, $m\ge4$. Write
$p_j$ for the chance of different colors on a uniform unordered
pair at Johnson distance $j$, and $G_j$ for the mean minimum
number of changes on a shortest path between them. Then
$$
 \begin{aligned}
 48G_4&\le 21+38p_1+p_2+11p_3+15p_4,\\
 G_4&\le \tfrac15+p_1+\tfrac14p_2+\tfrac14p_3+\tfrac5{16}p_4 .
 \end{aligned}                                                     \tag{1}
$$
Neither inequality needs antipodality.

Take a core of $m-4$ points and four disjoint pairs outside it.
Choose one point from each pair, giving a four-cube. A square fixes
two of these choices. Of the six ways to add two points from the
two free pairs to the fixed set, four are on the square. The two
others, taking a whole free pair, are adjacent to all four corners.

When the colors alternate around the square, mark a color by
sampling one of these two other sets uniformly and taking its
color, independently on each alternating square. **The diagonal
of that color has cost zero.** Use the sampled set as its middle
vertex. Assign cost two to the other diagonal. On a nonalternating
square assign cost zero for equal ends, one for different ends.
These costs are achieved by the two-step paths on the square.
Use the actual change cost on every edge.

Between opposite vertices of the cube minimize total cost over
orders of crossing the four coordinates in blocks of one or two.
Each block uses only its own coordinates. Concatenating the paths
gives a shortest Johnson path, even if a sampled outside vertex
has been used. Write $T$ for the sum of the eight minima and $C$
for the number of differently colored opposite pairs.

### Two local tests

Use scores $v,v'$ on marked three-cubes, specified in
[the integer checker](four_exchanges.cpp) by the arrays `score`
and `other`. They are invariant under coordinate permutations,
bit translations and color reversal, the last reversing also the
chosen color on each marked square. The following are the two
finite facts needed.

* On **every** four-cube with arbitrary choices of marks on
  alternating squares, summing over its eight three-faces gives
  $$
     48T\le\sum v+15C,\qquad 96T\le\sum v'+30C.                  \tag{2}
  $$
* Color all triples of six points. Write $c_i$ for the proportion
  of differently colored pairs at distance $i$. Pair the six
  points uniformly and take the three-cube of its transversals.
  Mark its alternating squares by the sampling rule above, using
  the two extra triples at each square. Then
  $$
   \begin{aligned}
    \mathbb E v&\le21+38c_1+c_2+11c_3,\\
    \mathbb E v'&\le96/5+96c_1+24c_2+24c_3 .
   \end{aligned}                                                  \tag{3}
  $$

Take the core and pairs uniformly. A random opposite pair of the
four-cube is a uniform pair at distance four by symmetry. Therefore
$\mathbb E T/8\ge G_4$ and $\mathbb E C/8=p_4$. A random three-face
is a uniform core of size $m-3$ with a uniform six-set outside,
paired uniformly. Indeed fix the remaining coordinate and include
its chosen point in the core. The three-face marks have exactly
the distribution in (3), including independence of the samples.
The six-set with this core samples each of the first three
distance classes uniformly, so $\mathbb E c_i=p_i$. Take
expectations of (2), divide by eight and use (3). This proves (1).

### Integer replay

From this directory run

```sh
g++ -O3 -std=c++17 four_exchanges.cpp -o /tmp/four-exchanges
leancap-run /tmp/four-exchanges
# six points: 524288 patterns, tight 180 495
# four-cubes: 222 sign orbits, 17109811 markings, tight 165 150
```

The routine `classes` numbers the orbits of marked three-cubes
by first occurrence. Use the increasing pair of integer masks for
the vertex colors and the marked colors, requiring zero mark bits
on nonalternating squares. Vertices are numbered by binary strings.
Squares are ordered by the mask of free bits and then by their
least vertex. Propagate each new index under the stated symmetries.
There are 27 classes.

For (3), `test_six` fixes one color by reversal and checks every
other bit. List the 15 pairings by ordering the two points in each
pair and ordering the pairs by first point. For each pairing sum
over marks, multiplying the expectation by 64. Each square with
distinct extra colors contributes one independent fair bit.
If $S,S'$ sum the scaled scores across pairings and $C_1,C_2,C_3$
are the cut counts out of $90,90,10$, check
$$
 \begin{aligned}
 3S&\le32(1890+38C_1+C_2+99C_3),\\
 3S'&\le32(1728+96C_1+24C_2+216C_3).
 \end{aligned}
$$
These are (3) after clearing denominators.

For (2), `test_four` takes one coloring per orbit and tries all
subsets of its alternating squares as the squares marked one.
It reads the scores on the eight faces. The distance calculation
splits at every possible intermediate cube vertex for distances
three and four, using the specified edge and diagonal costs.
In the completely alternating case it suffices to use only
two blocks of two for an upper bound. This costs zero for two
ends with a common free diagonal neighbor, at most two if either
has such a neighbor, and at most four otherwise. All checks use
integers.

## The spectral comparison

Suppose $N$ is odd, $s$ is a nonnegative integer and the eleven-sets
of twenty-two points carry complementary palettes from $[N]$.
Assume Hamming distance at most $2s+1$ on each Johnson edge with
equality allowed only for sizes summing to $N$.
Let $D_i$ denote the mean Hamming distance at Johnson distance $i$
and use the sign of $2|P(X)|-N$ as the coloring above. We prove
$$
                        N-22s\le\frac{74821}{24960}<3.            \tag{4}
$$

By the edge bound and integrality, Hamming distance on a shortest
path of four steps is bounded by $8s$ plus the number of changes.
Use (1) together with [nine routes](Nine-Routes.md#a-full-unit-of-edge-slack)
at coefficient one to obtain
$$
 D_4\le8s+\frac{21+38p_1+p_2+11p_3+15p_4}{48},\qquad
 D_3-D_1\le4s+\frac{p_1+8p_2+7p_3}{18}.
$$
Thus
$$
 48\big[5D_4+3(D_3-D_1)-52s\big]\le
                  105+198p_1+69p_2+111p_3+75p_4 .               \tag{5}
$$

For any antipodal sign the disagreement vector is a convex
combination of the [level vectors](Twenty-Points.md#distance-averages-on-a-slice)
$b=(b_1,b_2,b_3,b_4)$ on odd levels $j$, with
$$
 b_i=\tfrac12\left(1-
 \frac{\sum_{\ell=0}^j(-1)^\ell\binom j\ell\binom{11-j}{i-\ell}^2}
      {\binom{11}i^2}\right).
$$
Use zero outside the binomial range. Put
$A=5b_4+3(b_3-b_1)$ and $B=105+198b_1+69b_2+111b_3+75b_4$.
Direct substitution gives

| $j$ | $A$ | $B$ |
|---:|---:|---:|
| 1 | $26/11$ | $2124/11$ |
| 3 | $1181/363$ | $15047/55$ |
| 5 | $2107/726$ | $370541/1210$ |
| 7 | $9457/3630$ | $1178261/3630$ |
| 9 | $88543/36300$ | $369089/1100$ |
| 11 | $1561/660$ | $74821/220$ |

Sum the lower bound $26/11$ on $A$ over the $N$ membership
signs of the names, which are all antipodal. Apply the upper bound
$74821/220$ on $B$ to the antipodal sign of the palette surplus.
Equation (5) gives $48(26N/11-52s)\le74821/220$, proving (4).

## Applying the comparison

For rank ten absorb $q-1$ into every weight and put $d=10-r$.
If the price could be beaten, equalize all weights at $s$ by
adding stars. The budget, padding with unused names, becomes
$22s+2d+1$. Extend to [complementary increasing palettes](Cut-Paths.md#an-integer-inequality-on-every-path).
The palettes of adjacent eleven-sets have at least $10s+d$ names
in common from their shared ten-set. The same is true on their
complements, giving the edge bound and its equality condition.
This contradicts (4).

For higher ranks with at most 21 points marked, first use
[median components](Nine-Routes.md#the-median-components-carry-actual-palettes)
on the original weights with $t=11$. Adjacent palettes of the
reduced layer retain the intersection and union inequalities
there. Equalizing now gives exactly the edge hypotheses of (4)
and again a contradiction. Smaller ranks are covered by
[nine routes](Nine-Routes.md#applying-the-bound). In every case
the ordinary $d$-fold construction and the stars give the matching
upper bound.

The palette proof uses the common realization by signs in (5),
in addition to constraints on the surplus alone. The
[separate five-exchange result](Five-Exchanges.md#theorem)
gives the one-change path for all antipodal signings through
dimension ten. Dimension eleven is still open.
