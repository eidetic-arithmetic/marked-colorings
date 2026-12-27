# Coupling the diagonals in a five-cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Price at rank twelve

On $KG(26,12)$ at every fold $12q-r>0$, $0\le r<12$, and with
arbitrary nonnegative integral point weights of sum $W$, the price is
$$
                           26q-2r+W .
$$
On $KG(2k+2,k)$, $k\ge2$, at demand $d+e(S)$, $1\le d\le k$, the
price is $W+2d+2$ if $k\le12$ or **at most 25 points** are marked.

The new ingredient is to retain the sixteen individual shortest-path
costs in a five-cube. Each cost puts a restriction on a specific
diagonal in **every** four-face. When several costs put restrictions
on the same diagonal we impose them together. In a cube colored by
parity on three or four of its coordinates, we also charge the same
marked three-face from its two incident four-faces, with opposite
corrections. This eliminates an inconsistency between the two
independent minima over markings.

## The metric inequality

For $m\ge13$ take an antipodal two-coloring $h$ of the $m$-sets of
$2m$ points. Let $\rho$ be a pseudometric with
$$
             \rho(X,Y)\le 2s+{\bf1}_{h(X)\ne h(Y)}
$$
on Johnson edges, for $s\ge0$. Let $p_i$ be the disagreement
probability and $D_i$ the mean of $\rho$ at Johnson distance $i$.
Put $d_i=D_i-2is$.

Take the first, second and fourth lines of
[the coefficient file](thirteen_cubes.txt), dividing by $10^{12}$,
as $a_0,\ldots,a_3$, $b_0,\ldots,b_5$, and $c_1,\ldots,c_4$.
For the [slice multipliers](Twenty-Points.md#distance-averages-on-a-slice)
write
$$
 B_i(j;t)=\frac12\left(1-
  \frac{\sum_{\ell=0}^j(-1)^\ell\binom j\ell\binom{t-j}{i-\ell}^2}
       {\binom ti^2}\right),\qquad
 L_m=\max_{\substack{0\le j\le m-1\\ j\ {\rm even}}}
              \sum_{i=1}^4 c_i B_i(j;m-1).
$$
Then
$$
 \begin{aligned}
 A(d)&:=a_0d_1+a_1d_2+a_2(2d_5-d_1-d_4)+a_3(2d_5-d_2-d_3)\\
     &\le b_0+\sum_{i=1}^5 b_i p_i + L_m + 2/1000 .
 \end{aligned}                                                      \tag{1}
$$
All four $a_i$ are nonnegative.

### Two comparisons in a five-cube

Use a core of $m-5$ points and a matching on ten other points.
Choosing one point in each pair gives a five-cube. On a square
whose colors alternate, sample independently and uniformly one
of the two off-square sets obtained by taking both points of one
of the two free pairs. Mark the square with its color. The diagonal
of that color costs zero changes, using the sampled set in the
middle. The other diagonal costs two. On other squares use the
cost of the better two-edge path. These are the
[free diagonal rules](Four-Exchanges.md#two-four-step-inequalities).

Write $g(X,Y)$ for the minimum number of changes of $h$ over all
shortest Johnson paths between the endpoints. Write $G_i$ for
the mean at distance $i$. In the five-cube let $v_u$ be the value
of $g$ on the opposite pair $u$. For $r=1,2$, among unordered
pairs of distinct opposite pairs, take those with cross distances
$r,r,5-r,5-r$. Let $M_r$ be the mean of $\min(v_u,v_v)$ in that
group. There are 40 such pairs for $r=1$ and 80 for $r=2$.

The sum of the four cross distances in $\rho$ is at least twice
the larger of the two opposite distances, by the triangle
inequality. The smaller distance is at most $10s+\min(v_u,v_v)$.
Averaging as in the [four-cube comparison](Twelve-Pairs.md#comparing-diagonals)
over the indicated group and over uniform cores and matchings gives
$$
          2d_5-d_r-d_{5-r}\le\mathbb E M_r .
$$
Each distance class really is uniform by permutation symmetry.
Since $d_i\le G_i$ and $G_1=p_1$,
$$
       A(d)\le a_0 p_1+a_1 G_2+\mathbb E(a_2 M_1+a_3 M_2).          \tag{2}
$$

### An even coloring on a smaller slice

For distinct points $i,j$, color the $(m-1)$-sets $Y$ avoiding
both by
$$
                  {\bf1}_{h(Y+i)\ne h(Y+j)} .
$$
This coloring is **even** under complement on the remaining
$2m-2$ points. Let $q_l$ be its disagreement probability at distance
$l$, averaged over the choice of $i,j$. By the spectral formula
only even levels occur, so
$$
                        \sum_{l=1}^4 c_l q_l\le L_m .               \tag{3}
$$
In a five-cube fix an axis. Color the remaining four-cube by
whether the two ends of the corresponding edge along the axis
differ. Denote the cut proportion at distance $l$ in this
four-cube, averaged over all five axes, by $\widehat q_l$.
Also write $\widehat p_i$ for the cut proportion at distance $i$
in the five-cube. Symmetry gives
$\mathbb E\widehat q_l=q_l$, $\mathbb E\widehat p_i=p_i$.

### Two nonnegative averages

We use vectors given in the final two sections of
[the coefficient file](thirteen_cubes.txt). The first group uses
the [six-point test](Five-Exchanges.md#a-square-on-the-extensions-of-four-points).
Color all triples on six points. For each row with type $j$
and vector $w$, order the points uniformly. Independently reverse
colors with probability $1/2$ and independently read every triple
at its complement with probability $1/2$. The four-bit integer $K$
records the colors on triples of the first four points, bit $i$
for omission of the $i$th point, indexing from zero. Write $L_x$
for the six-bit integer of colors at pairs of those four points
extended by $x$, reading pairs by increasing bit mask, least
significant bit first. With $x,y$ the fifth and sixth points put
$$
 \psi(x)={\bf1}_{K=2^j-1} w(L_x),\qquad
 Q_6=\sum_{\rm rows}\mathbb E_{\rm labeling}
                   \left(\psi(x)^2+11\psi(x)\psi(y)\right).
$$
On sampling the triples outside a uniform core of size $m-3$,
$\mathbb E Q_6\ge0$. Indeed, for the complementary reading
use the other core of size $m-3$ outside the entire configuration
and globally complement the arguments. Fixing the core and the
first four points in either reading leaves $m-1\ge12$ choices.
Each row's average is the mean square of the sum on twelve
distinct choices divided by twelve.

For the second group, the class of a four-face $F$ is that of
its **unmarked** binary coloring under coordinate permutations,
bit translations and color reversal. Use each row of type $j=0,1$
as a function $u$ on these classes. For the parallel facets $F,F'$
normal to a given axis, write $\sigma$ for the mean product of the
two colors in sign notation at corresponding vertices. Put
$$
 Q_5=\sum_{\rm rows}\frac1{10}\sum_{\rm axes}
   \left(u(F)^2+u(F')^2+18\sigma^j u(F)u(F')\right),               \tag{4}
$$
using $\sigma^0=1$. Then $\mathbb E Q_5\ge0$.
Fix the core, the other four pairs and a uniform transversal of
them. For each further point form the four-face using that point.
Use its $u$ value if $j=0$, and multiply it by the sign at the
fixed transversal if $j=1$. There are $m-3\ge10$ further points.
Average the square of the sum on ten distinct points divided by
ten. Averaging also over the transversal gives precisely the
claimed nonnegativity, since the two normal-axis points are
uniform distinct choices and the squares of their signs are one.

### The two finite inequalities

Use the third line of the file, divided by $10^{12}$, as scores
$w_1,\ldots,w_{27}$ on marked three-cubes in the
[marked class order](Four-Exchanges.md#integer-replay). Put
$\varepsilon=1/1000$.

On the triples of six points let $u_i$ denote the cut proportions
and $t_2$ the mean minimum changes at distance two. Take the
expected score $\bar w$ of the marked transversal three-cube
over the fifteen matchings and the free diagonal sampling rule.
The first finite test gives for every triple coloring
$$
       a_0 u_1+a_1 t_2+\bar w+Q_6
                   \le b_0+\sum_{i=1}^3 b_i u_i+\varepsilon .       \tag{5}
$$

In the five-cube let $\bar w_5$ be the average score of the forty
marked three-faces. The second finite test gives
$$
     a_2 M_1+a_3 M_2+Q_5
       \le \bar w_5+b_4\widehat p_4+b_5\widehat p_5+
                   \sum_{l=1}^4 c_l\widehat q_l+\varepsilon.      \tag{6}
$$
The test uses every coloring and every marking, with the costs
$v_u$ constrained as described below.

A uniform three-face in (6) has exactly the distribution used
in (5) after adjoining the fixed points to the core. Its six
off-square pairs of extra choices are the same in either model.
Also a shortest path at distance two in (5) lifts to a shortest
Johnson path, so $\mathbb E t_2\ge G_2$. Average and add (5) and
(6), using $\mathbb E\bar w=\mathbb E\bar w_5$, the two
nonnegative averages, (2) and (3). This proves (1).

### Individual diagonal constraints

For (6) try an integer for each $v_u$ with the parity of the
endpoint disagreement, between that disagreement and the minimum
number of changes on an ordinary shortest cube path. These are
necessary bounds on $g$. On each four-face $F$ compute eight
costs $t_F(x)$ between opposite vertices $x,y$ of $F$. Use the
[marked four-cube costs](Four-Exchanges.md#integer-replay)
obtained by crossing the four coordinates in blocks of one or
two, permitting just two blocks of two when all squares alternate.
All these costs are achieved on shortest Johnson paths.

Write $x',y'$ for the corresponding vertices in the opposite
facet. Let $e_x,e_y$ be the indicators of color change on
$xx',yy'$, and let $u,v$ be the five-cube diagonals $xy',yx'$.
Routing in $F$ and then crossing to its opposite proves both
constraints
$$
          t_F(x)=t_F(y)\ge\max(v_u-e_y,\ v_v-e_x).                  \tag{7}
$$
Each $v_u$ thus affects one specific diagonal on **all ten**
facets. The right side in (7) has the parity of the four-face
endpoints' disagreement.

Before minimizing costs on different facets separately we correct
the three-face scores in two cases. Write the fifth line of the
file, divided by $10^{12}$, as
$\lambda_{19},\lambda_{21},\ldots,\lambda_{27}$. A coloring is
parity on $r$ coordinates when it is their sum modulo two up to
constant. Call those coordinates active.

* For parity on three coordinates, adjust occurrences of class
  19. Add $\lambda_{19}$ in facets fixing an active coordinate
  and subtract it in facets fixing an inactive coordinate.
* For parity on four coordinates, do the same with
  $\lambda_i$ for each class $21\le i\le27$.

These adjustments sum to zero. Class 19 has parity on two of its
three coordinates, and the classes 21 through 27 have parity on
all three, as can also be checked by the class numbering. Thus in
either case an adjusted three-face fixes one active and one
inactive coordinate, and the two incident facets use opposite
adjustments. Write $w_F(H)$ for the adjusted score of a three-face
$H$ within $F$. For every marking,
$$
 b_4\widehat p_4+\bar w_5 =
 \frac1{80}\sum_F \left(b_4 C_F+\sum_{H\subset F}w_F(H)\right),     \tag{8}
$$
where $C_F$ counts opposite pairs in $F$ of different colors.
Each distance-four pair lies in one facet and each three-face
in two.

For each choice of the sixteen $v_u$, replace each parenthesis
in (8) by its minimum over the markings of $F$ satisfying (7).
If any minimum is empty the choice is impossible. Otherwise this
gives a lower bound on the right side of (6), which is what the
checker uses. This step relaxes consistency of the markings of
different facets only **after** canceling the score adjustments.

## Integer replay

The [checker](thirteen_cubes.cpp) includes
[four_exchanges.cpp](four_exchanges.cpp). From this directory run

~~~sh
g++ -O3 -std=c++17 thirteen_cubes.cpp -o /tmp/thirteen-cubes
leancap-run /tmp/thirteen-cubes < thirteen_cubes.txt
# spectrum OK
# six points: 690 orbits, least slack 2878432954560
# four-cubes: 222 sign orbits, 17109811 markings
# five-cubes: 648843 representatives, 2615062 lists, least slack 479294314332
~~~

The first five lines of the file were specified above. Next comes
the number of rows for $Q_6$ and those rows, then the number for
$Q_5$ and those rows. Each row starts with its type and the number
of nonzero entries, followed by index-value pairs, with indices
from zero. Divide the values by $10^6$. Thus the Gram matrices
of these vectors have the same scale $10^{12}$ as the first
five lines. The two least slacks use denominators
$2880\cdot10^{12}$ and $480\cdot10^{12}$ respectively.

* For (5) the checker uses the 720 orders and both independent
  reversals, marking all equivalent colorings seen. These
  symmetries preserve the expected score as they permute the
  matching cubes and their extra choices. The average score uses
  denominator $15\cdot64$ by summing over fair choices on all
  alternating squares with distinct extra colors. For $t_2$
  try every common neighbor.
* For (7) and (8), the unmarked four-cube classes are numbered
  from zero by increasing least 16-bit mask. In each representative
  use the smaller endpoint to index each opposite pair. Tabulate
  the minimum parenthesis of (8), first at the eight actual
  costs and then at lower bounds on them by propagating the
  minima downwards. With parity fixed, each lower bound after
  truncation to zero is encoded by its integer quotient by two,
  a ternary digit. Store the three versions of the table, with
  the two adjusted ones used only in the specified cases. The
  least masks for parity on two, three and four coordinates are
  $4080,15555,27030$. In these cases the active count on a facet
  determines whether it fixed an active coordinate.
* For (6) the [five-cube reduction](Five-Exchanges.md#the-numerical-bound-and-replay)
  sends a facet with least class to the last-bit-zero face, in
  canonical coordinates. Minimize the opposite mask under its
  stabilizer. The bound and constraints are invariant under
  permutations, bit translations and color reversal, so at least
  one representative survives per orbit. Compute ordinary upper
  bounds by trying each possible last coordinate. Start all
  $v_u$ at their least values and try their permitted values in
  turn, updating the maximum in (7). Empty minima allow pruning
  because the remaining entries can only increase the thresholds.
  At each surviving list sum the two groups of minima for $M_r$.
  The denominators of $\widehat q_l$ are $160,240,160,40$ in order,
  counting a choice of axis and of the unordered distance-$l$
  pair in the remaining four-cube.

Products in the Gram matrices are accumulated in signed 64-bit
integers. Each entry is at most $256(4\cdot10^6)^2$ in magnitude.
The sums of scaled square terms, spectral products and slack tests
use signed 128-bit arithmetic.

## Applying the inequality at thirteen

For $m=13$, write $B(j)=(B_1(j;13),\ldots,B_5(j;13))$.
The spectral test in the checker gives, for every odd
$j=1,\ldots,13$,
$$
 A(B(j))\ge 1=A(B(1)),\qquad
 b_0+\sum_{i=1}^5 b_i B_i(j;13)+L_{13}+2/1000<599/200 .
$$
It uses the common denominator $1325095200$ for the multipliers
on both slices, including the even levels on twelve-sets.

Suppose complementary palettes on thirteen-sets have $N$ names,
$N$ odd, with Hamming distances at most $2s+1$ on Johnson edges
for a nonnegative integer $s$, and equality only for sizes summing
to $N$. Use this metric and the antipodal sign of $2|P(X)|-N$
in (1). Indeed equal signs preclude equality, so the integral
distance is then at most $2s$. On applying the level
bounds to this sign the right side is strictly below $599/200$.
For the left side sum over the membership signs of all names.
They are antipodal too, so each disagreement vector is a convex
combination of the odd-level vectors $B(j)$. Since
$B_i(1;13)=i/13$, the left side for $N\ge26s+3$ is at least
$$
       N\min_{j\ {\rm odd}} A(B(j))-26s A(B(1)).
$$
This is at least three, a contradiction.

At rank twelve a saving gives such palettes with $N=26s+2d+1$
by [equalization and the increasing extension](Four-Exchanges.md#applying-the-comparison).
At higher ranks with at most 25 marked points first take $t=13$
in the [median component reduction](Nine-Routes.md#the-median-components-carry-actual-palettes),
then equalize as there. Smaller ranks follow from
[the previous theorem](Twelve-Pairs.md#the-price). The matching
upper bound uses the ordinary $d$-fold construction and stars.
For the stated fold at rank twelve add $q-1$ units to every weight
and use $d=12-r$.

## Higher demands by selected sphere increments

At demand $d+e(S)$ on $KG(2k+2,k)$, $1\le d\le k$, with
arbitrary nonnegative integer weights of total $W$, the price is
$2d+2+W$ in each row below if either the rank or the support
satisfies the indicated bound.

| Minimum $d$ | Maximum $k$ | Maximum support in any rank |
|---:|---:|---:|
| 1 | 12 | 25 |
| 2 | 24 | 49 |
| 3 | 42 | 85 |
| 4 | 65 | 131 |
| 5 | 94 | 189 |
| 6 | 128 | 257 |
| 7 | 166 | 333 |

For the last six rows use [the selected-radius test](Sphere-Spectrum.md#a-reusable-test-for-choosing-radii)
with (1) here in place of its four-step inequality. Specifically
use local weight 100, together with the weights $w_r$ and number
$\lambda$ in [five_spheres.py](five_spheres.py). For the lower
test put $P=(1300+\sum_r w_r)/m$, since $A((i)_i)=13$. Take
the minimum over odd $j$ of
$$
        100 A(B(j))+\sum_r w_r (B_r(j;m)-B_{r-1}(j;m)),
$$
using the full $m$-dimensional multipliers and $B_0=0$.
The minimum equals $P$, attained at $j=1$. Consequently
$(N-2ms)P$ is at most
$$
\begin{aligned}
 &\max_{j\ {\rm odd}}\left[
 100\left(b_0+\sum_{i=1}^5 b_i B_i(j;m)+L_m+2/1000\right)
                -\lambda B_1(j;m)\right] \\
 &\qquad +\max_{0\le u\le(m+1)/2}
             \left[\lambda\Delta_1(u)+\sum_r w_r\Delta_r(u)\right].
\end{aligned}
$$
Indeed add the [single increment bounds](Sphere-Spectrum.md#one-inequality-at-every-radius)
to (1) and use $p_1=\mathbb E\Delta_1(u)$ over rows. All level
comparisons here use the same sign and the same palette as (1).

The rational checks use the file of coefficients above and
[the sphere routines](sphere_spectrum.py). Run
`python3 -B five_spheres.py`. Dividing by $P$ and rounding up
to millionths gives these bounds on $N-2ms$.

| Dimension $m$ | Bound | Dimension $m$ | Bound | Dimension $m$ | Bound |
|---:|---:|---:|---:|---:|---:|
| 25 | 4.947736 | 94 | 10.997395 | 129 | 12.997544 |
| 43 | 6.961333 | 95 | 10.993654 | 166 | 14.989417 |
| 66 | 8.981182 | 128 | 12.982202 | 167 | 14.995472 |

These dimensions cover every additional rank beyond the
[four-step table](Sphere-Spectrum.md#the-finite-ranges), taking
$m=k+1$. Each bound is strictly below $2d+1$. As above, at higher
ranks reduce to the largest checked dimension in the corresponding
demand range by medians if the stated support condition holds.
