# A path through every edge and the price at rank nine

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $KG(20,9)$ with arbitrary nonnegative integral point weights
of sum $W$, the price at every positive fold $9q-r$, $0\le r<9$,
is
$$
                             20q-2r+W.
$$
This uses the actual color palettes. It leaves open whether every
antipodal signing of the ten-sets admits a shortest path to a
complement changing sign only once.

The gap proved below is quantitative. On the middle layer,
suppose $N$ subsets of the layer each contain exactly one of
every two complementary sets. Let $P(X)$ list the indices of
the subsets containing $X$. For $N$ odd and $s$ a nonnegative
integer, suppose that on every Johnson edge $XY$ the Hamming
distance between these lists is at most $2s+1$, with equality
permitted only if their sizes sum to $N$. Then
$$
                 \frac{51}{200}(N-20s)
                         \le \frac{40033}{54000}.                 \tag{1}
$$

To get the theorem put $d=9-r$ and increase every point weight by
$q-1$, obtaining total $W'$. A saving would give a cover at base
demand $d$ with $W'+2d+1$ names, padding if necessary. Equalize
all weights at $s$ by adding stars. Extend the names to
[maximal intersecting families](Cut-Paths.md#an-integer-inequality-on-every-path)
and take their palettes on the ten-sets. The new budget is
$N=20s+2d+1$. Adjacent palettes have intersection of size at
least $9s+d$ from their shared nine-set. Their union has size at
most $N-9s-d$ by the opposite edge. This gives both edge conditions.
But (1) is impossible for $N-20s\ge3$. The ordinary Kneser upper
bound together with stars gives the other direction.

## Covering all ninety edges

Use the triples of six points as in the
[three-exchange argument](Three-Exchanges.md#a-local-inequality-on-twenty-triples).
For **any** binary coloring let $C_i$ count unordered cut pairs at
distance $i$. For each of the ten opposite pairs one can choose
twenty shortest paths with repetitions allowed such that

* every one of the ninety edges occurs at least once across the
  two hundred paths,
* their total number $T$ of changes satisfies
  $$
               162T\le20(19C_1+8C_2+63C_3).                      \tag{2}
  $$

Here is the [integer replay](loaded_paths.cpp). For each opposite
pair list the 36 shortest paths. Record their least cost in color
changes and also the least cost subject to going through each
specified edge when possible. For each of the ninety edges in
turn, reserve one path through it from a pair having fewer than
twenty reservations, minimizing the additional cost above the
unrestricted minimum. Break ties first by the number of reservations,
then by pair index. Complete each list of twenty with minimum-cost
paths. The program checks that each reservation succeeds and (2)
holds for every coloring up to simultaneous reversal.

```sh
g++ -O2 -std=c++17 loaded_paths.cpp -o /tmp/loaded-paths
leancap-run /tmp/loaded-paths
# 524288 patterns, 20 paths per pair, tight 46
```

## The edge slack

Work on all $m$-sets of $2m$ points, $m\ge3$. Denote by $D_i$
the mean Hamming distance between palettes at Johnson distance $i$.
Let $h$ be the sign of $2|P(X)|-N$ and $p_i$ its probability of
disagreement at distance $i$. For edges put
$$
       E(X,Y)=2s+\mathbf1_{h(X)\ne h(Y)}-|P(X)\triangle P(Y)|.
$$
This is nonnegative by the edge conditions and integrality.
Take any core of size $m-3$ and six more points, and use all
twenty extensions of the core by triples. Apply (2) to $h$ there.
By the triangle inequality, each path bounds the distance of its
ends by $6s$ plus its changes minus all its edge slacks. Every
edge slack is subtracted at least once. Average over these paths
and over uniform placements of the core and six points. The ten
pairs of opposite triples sample the distance-three pairs uniformly,
and the three distance classes in (2) have sizes $90,90,10$.
Thus for $\lambda=90/200=9/20$,
$$
 D_3\le 6s+\frac{19p_1+8p_2+7p_3}{18}
                  -\lambda(2s+p_1-D_1).                         \tag{3}
$$

## Spectrum of one name

For a sign $f$ opposite at complements write $p_t(f)$ for the
mean disagreement at distance $t$. Its list of disagreements is
a convex combination over odd $1\le j\le m$ of the lists
$$
 b_t(j)=\frac12\left(1-
 \sum_{i=0}^{\min(j,t)}(-1)^i\binom ji
  \frac{\binom{m-j+i}t\binom{m-i}{t-i}}{\binom mt^2}
 \right).                                                        \tag{4}
$$

Indeed let $U_j$ be spanned by the functions $u_R(X)=\mathbf1_{R\subset X}$
for $|R|\le j$, with $U_{-1}=0$. Averaging at distance $t$
takes $u_R$, $|R|=j$, to a function of $X\cap R$. When $i$
points of $R$ are missing, the probability of including $R$
after the exchange is the binomial ratio in (4). Expand this
function in the indicators $u_S$ for $S\subseteq R$. Inclusion-exclusion
gives the displayed alternating sum as the coefficient of $u_R$.
The averaging operator is symmetric and therefore acts by this
scalar on $U_j\cap U_{j-1}^\perp$. Complementation has scalar
$(-1)^j$ there by expanding $\prod_{i\in R}(1-u_{\{i\}})$.
Consequently only odd $j$ occur in $f$. Its squared projection
norms for uniform probability sum to one since $U_m$ is the whole
space. Taking the inner product with the averaged sign gives the
claim.

At $m=10$ substitution in (4) gives

| $j$ | $b_3-\lambda b_1$ | $(19b_1+8b_2+7b_3)/18-\lambda b_1$ |
|---:|---:|---:|
| 1 | $51/200$ | $479/1800$ |
| 3 | $2261/6000$ | $14767/27000$ |
| 5 | $293/900$ | $32207/48600$ |
| 7 | $9947/36000$ | $1391453/1944000$ |
| 9 | $97/375$ | $40033/54000$ |

Use the minimum of the first numerical column separately for
the membership sign of each name. Use the maximum of the second
for $h$, which is also odd. With (3) this gives
$$
  \frac{51}{200}N\le D_3-\lambda D_1
        \le (6-2\lambda)s+\frac{40033}{54000}.
$$
This proves (1). In other dimensions the same argument uses
the minimum and maximum in the two columns formed from (4).
