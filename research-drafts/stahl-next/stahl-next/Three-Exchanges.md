# Three exchanges at a time on the middle layer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Every antipodal two-coloring of the nine-sets of eighteen points
has a shortest path from a set to its complement with **one**
color change. A step exchanges a point in the set for a point outside.

Consequently the marked price on $KG(18,8)$ at **every** positive
fold $8q-r$, $0\le r<8$, with arbitrary nonnegative integral point
weights of sum $W$, is
$$
                         18q-2r+W.
$$
This follows by the [directed cut criterion](Cut-Paths.md#relation-to-instability-in-consensus).
It also proves the antipodal case of the geodesic instability
question there for $n=18$, $k=8$. The proof uses all possible
exchanges on the full middle layer. The corresponding question on
one fixed matching with prescribed diagonals remains separate.

## A bound in every larger dimension

Let $m\ge9$. Color the $m$-sets of $2m$ points arbitrarily.
For endpoints at Johnson distance $j$ let $g_j$ be the minimum
number of color changes on a shortest path between them.
For a uniformly random pair at this distance let $p_j$ be the
probability of different colors and $G_j$ the mean of $g_j$.
Write $b_j=\binom mj$. Then
$$
 \begin{aligned}
 G_1&\le B_1=\tfrac12+\tfrac1{2m},\\
 G_2&\le B_2=\tfrac34+\tfrac1{2m}-\tfrac1{4b_2},\\
 G_3&\le B_3=\frac{17}{18}+
       \frac1{36}\left(\frac{19}m-\frac8{b_2}+\frac7{b_3}\right).
 \end{aligned}                                                   \tag{1}
$$
In particular $G_3\le1295/1296$ at $m=9$.
These three estimates require **no antipodality**.

Put $m=3a+b$, $0\le b<3$, and $B_0=0$. Take a uniformly random
$m$-set and order its points and those outside independently at
random. Exchange the lists in corresponding blocks of three with
a last block of size $b$. Inside each block choose a shortest
path minimizing color changes. By permutation symmetry its endpoints
are a uniform pair at the given distance. No point participates
twice, so this gives a shortest path to a complement with at most
$$
                         aB_3+B_b                                \tag{2}
$$
changes for some choice of the lists. At $m=9$ the bound is
strictly below three. Oppositely colored ends force an odd number,
proving the theorem.

More generally put $k=m-1$. For $1\le d\le k$ the price of
$d+e(S)$ on $KG(2m,k)$ is $W+2d+2$ whenever (2) is strictly
less than $2d+1$. Indeed, suppose $W+2d+1$ names suffice. By adding
stars at lighter points equalize all weights at $s$, bringing
the budget to $N=2ms+2d+1$. Extend the names to
[maximal intersecting families](Cut-Paths.md#an-integer-inequality-on-every-path)
and take their palettes on the middle layer. Adjacent palettes
intersect in at least $ks+d$ names, from the shared $k$-set.
The same at their complements bounds the union by $N-ks-d$.
Thus Hamming distance is at most $2s+1$, with equality only
if the sizes sum to $N$. Color by whether the size exceeds $N/2$.
The path above has total Hamming length at most $2ms+aB_3+B_b<N$
although its end palettes are complementary. The matching upper
bound uses the ordinary Kneser construction and stars. Fold
$kq-r$ uses $d=k-r$ and $q-1$ more units at each point.

## A local inequality on twenty triples

On the triples of six points write $C_i$ for the number of
unordered differently colored pairs at distance $i$. There are
$90,90,10$ pairs respectively at distances $1,2,3$.
Let $T$ sum the ten values of $g_3$ for complementary pairs.
For every coloring,
$$
                   162T\le 19C_1+8C_2+63C_3.                    \tag{3}
$$

[The finite check](three_exchanges.cpp) numbers the triples by
increasing six-bit mask, so complementary indices add to 19.
Fix the last color by global reversal. For each remaining coloring,
count the cuts by comparing all 190 pairs. For each opposite pair
minimize over the $3!^2=36$ orders of removing and inserting points,
listed as all possible successive internal vertices. The check
prints the first failure if one occurs. From this folder run

```sh
g++ -O2 -std=c++17 three_exchanges.cpp -o /tmp/three-exchanges
leancap-run /tmp/three-exchanges
# 524288 patterns, least slack 0, tight 46
```

Choose a uniform core of size $m-3$ and six uniform further
points. Lift the triples by adjoining the core. Their opposite
pairs have exactly the same shortest paths in the full layer,
since the common and unused points cannot change. Each distance
class samples its full counterpart uniformly. Divide (3) by
$1620$ and average to get
$$
                  18G_3\le19p_1+8p_2+7p_3 .                     \tag{4}
$$

Likewise $G_2\le p_1+p_2/2$. On the pairs of four points let
$R$ count cut edges among twelve adjacencies, $S$ cut diagonals
among the three opposites. The sum of $g_2$ over diagonals is
$S$ unless a same-colored pair has all four neighbors opposite.
In that case the sum is two and $R=8,S=0$. Otherwise $R\ge2S$,
since each cut diagonal has four two-step paths and each edge
lies on two of the twelve paths. In either case the sum divided
by three is at most $R/12+S/6$. Average as before.

## Squared sums at three levels

For signs $f(X)$ write $z_j=1-2p_j$ for the mean product at
distance $j$, with $z_0=1$. Define
$$
 K_i=\frac{1}{\binom{2m}m\binom mi}\sum_{|D|=m-i}
      \left(\sum_{X\supset D} f(X)\right)^2
     =\sum_{j=0}^i\binom ij b_j z_j .
$$
All $X$ here have size $m$. For the equality, fix the first
$X$, then choose $D$ inside it and the $j$ exchanged points
from $X\setminus D$ and from outside $X$. In particular $K_i\ge0$.
Also
$$
                        K_2\le (m+2)K_1/2.                  \tag{5}
$$
Indeed summing the inner sums for the $m+2$ one-point extensions
of $D$ counts each $X$ twice. Apply Cauchy and count each
extension $m-1$ times. The ratio of the two normalizations
contributes $m/\binom m2=2/(m-1)$.

Now $K_1\ge0$ gives (1) for one step. For two use
$$
 (K_1-1)(1/m-1/b_2)+(K_2-1)/(2b_2)=z_1+z_2/2 .
$$
For three put
$$
 A=19/m-16/b_2+21/b_3,\quad B=8/b_2-21/b_3,\quad C=7/b_3.
$$
Then
$$
      19z_1+8z_2+7z_3=A(K_1-1)+B(K_2-1)+C(K_3-1).
$$
For $m\ge10$ all coefficients are nonnegative. At $m=9$ they
are $23/12,-1/36,1/12$ and (5) gives $K_2\le11K_1/2$. Thus in
both cases the right hand side is at least $-A-B-C$.
Substitute in (4) to get (1).
