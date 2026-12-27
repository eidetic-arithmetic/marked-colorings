# Nine paths and the marked coordinates

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $KG(2k+2,k)$, $k\ge2$, let $1\le d\le k$ and take arbitrary
nonnegative integral point weights $e_i$ of sum $W$. For demand
$d+e(S)$ the price is $W+2d+2$ if **either**
$$
               k\le 9d
     \qquad\text{or}\qquad
               |\{i:e_i>0\}|\le18d+1 .
$$
In particular one can use **nineteen arbitrary weights** even at
base demand one. In the first range the result applies to fold
$qk-r$ with $d=k-r$, $0\le r<k$, by adding $q-1$ units at every
point. In the second range the support counts all weights after
any such addition.

The proof gives a bound on systems of complementary palettes on
the middle layer. For $m\ge10$, suppose that $N$ is odd and that
on the $m$-sets of $2m$ points the palettes $P(X)\subseteq[N]$
are complementary at complements. Require distance at most $2s+1$
on Johnson edges, with equality allowed only for two sizes summing
to $N$, where $s$ is a nonnegative integer. Then
$$
 N-2ms\le \frac{16m^3+11m^2-131m-4}{36m(2m-5)}
                <\frac{2m}{9}+\frac{17}{24}.                    \tag{1}
$$
This uses no palettes off the middle layer.

## A full unit of edge slack

In the [six-point path cover](Loaded-Paths.md#covering-all-ninety-edges)
one can use **nine** paths for each complementary pair. With
the notation there, all ninety edges are covered and the sum $T$
of the numbers of changes satisfies
$$
               162T\le9(19C_1+8C_2+63C_3).                       \tag{2}
$$
The [integer check](nine_routes.cpp) uses the same 36 paths per
pair as candidates. For each coloring up to global reversal, run
through the ninety edges cyclically. When an edge is uncovered,
take a path through it with an available slot. Minimize in order
the cost above the best for that pair, the number of already
covered edges on the path and the number of its pair's occupied
slots, breaking ties by pair and path index. Mark **all three**
edges covered. Fill the remaining slots with minimum-cost paths.
Retry from another cyclic start on failure. The check requires a
successful cover satisfying (2) for every coloring.

```sh
g++ -O2 -std=c++17 nine_routes.cpp -o /tmp/nine-routes
leancap-run /tmp/nine-routes
# 524288 patterns, 9 paths per pair, latest start 21, tight 46
```

Write $D_i$ for the mean Hamming distance on pairs at Johnson
distance $i$ and $p_i$ for the mean disagreement of the sign of
$2|P(X)|-N$. By the [edge slack calculation](Loaded-Paths.md#the-edge-slack)
we can now subtract every nonnegative slack with coefficient
$90/(10\cdot9)=1$. In particular for every $0\le L\le1$,
$$
   D_3-LD_1\le(6-2L)s+ (19p_1+8p_2+7p_3)/18-Lp_1 .               \tag{3}
$$

## A spectral comparison in every dimension

Use
$$
                 L=\frac{(m-3)(m^2-6m+2)}{(m-2)(m-1)^2}
$$
which lies in $[0,1]$ for $m\ge10$. For the disagreement numbers
$b_i=b_i(j)$ of [one spectral level](Loaded-Paths.md#spectrum-of-one-name)
put $x=b_1=j(2m+1-j)/(2m^2)$. Thus $1/m\le x\le(m+1)/(2m)$
for $1\le j\le m$. We claim
$$
                    b_3-Lb_1\ge(3-L)/m.                          \tag{4}
$$
Indeed, with $z_i=1-2b_i$, $z_0=1$, we have
$$
 m^2 z_1z_i=i^2z_{i-1}+2i(m-i)z_i+(m-i)^2z_{i+1}
                      \quad(i=1,2).
$$
From a set at distance $i$, these are the counts of exchanges
decreasing, preserving and increasing distance, respectively.
Apply the averaging operators to a common eigenvector.
Substitution at $i=1,2$ gives, with $u=(m+1)/(2m)$,
$$
 b_3-3/m-L(x-1/m)=
 \frac{(x-1/m)(x-u)
   \big(4m^4(x+u)-6m^4+16m^3-20m^2\big)}{(m-2)^2(m-1)^2}.
$$
The last factor in the numerator is at most
$-2m^2(m^2-10m+10)<0$, proving (4). Apply (4) to the
membership sign of each name and sum. This gives
$D_3-LD_1\ge(3-L)N/m$.

For the upper bound apply the [three squared sums](Three-Exchanges.md#squared-sums-at-three-levels)
to the sign of $2|P(X)|-N$. Replacing $19$ by $19-18L$ changes
only the coefficient of $K_1-1$. That coefficient becomes
$$
 \frac{19-18L}{m}-\frac{16}{\binom m2}+\frac{21}{\binom m3}
       =\frac{m^3+54m^2-43m-120}{m(m-2)(m-1)^2}>0 .
$$
The other two are nonnegative for $m\ge10$. Thus the last part
of (3), after the term $(6-2L)s$, is at most
$$
         \frac{34-18L+(19-18L)/m-8/\binom m2+7/\binom m3}{36}.
$$
Multiply by $m/(3-L)$ to obtain the first bound in (1).
Subtracting it from $2m/9+17/24$ gives
$(7m+8)/(72m(2m-5))>0$.

## The median components carry actual palettes

Suppose a saving gives $N=W+2d+1$ names. Put $m=k+1$ and
use the [complementary increasing extension](Cut-Paths.md#an-integer-inequality-on-every-path).
On the middle layer, color $X$ by whether $|P(X)|\le e(X)+d$.
This is an antipodal coloring. For neighbors $X,Y$,
$$
 |P(X)\cap P(Y)|\ge e(X\cap Y)+d,\qquad
 |P(X)\cup P(Y)|\le e(X\cup Y)+d+1 .                              \tag{5}
$$
The latter uses the opposite intersection. For an exchange of
two zero-weight points within a color, [the distance bound](Johnson-Trees.md#which-repetitions-cost-anything)
is zero. Thus the **entire palette** is constant on every
monochromatic connected component of any slice with only
zero-weight points free to vary.

Take $t\le m$. If all weights are supported on at most $2t-1$
points, choose that many markers including the support. Apply
[the median construction](Johnson-Medians.md#the-slice-construction)
to the coloring above. At each $t$-set of the smaller ground use
the common palette of the selected component. The smaller ground
consists of the markers and a new point of weight zero.
The palettes are complementary by the choice of the components.
Each adjacent pair of selected components has an actual adjacent
pair of representatives. The intersection and union of the two
sets of markers agree with those of the corresponding small sets.
All weights outside the markers vanish, so (5) holds unchanged
on the smaller layer. This argument needs neither a simultaneous
choice of representatives nor an extension to all smaller levels.

## Applying the bound

For $m<10$ use [the matching result](monochromatic-steps.md#theorem)
through $m=8$ and [the nine-set result](Three-Exchanges.md#theorem)
at $m=9$. Otherwise put $t=\min(m,9d+1)$. If $t=m$ use the
original palettes directly. If $t<m$, the support condition
gives at most $18d+1=2t-1$ markers as above.

On this $2t$-point ground equalize all weights at $s$ by adding
one new name per extra unit at a point, present precisely at
sets containing the point. This preserves (5) and complementarity
and gives budget $2ts+2d+1$. By (5) the resulting edge distances
are at most $2s+1$, and equality forces the two sizes to sum to
the budget. But (1) in dimension $t$ now gives
$$
               2d+1<2t/9+17/24\le2d+67/72 ,
$$
a contradiction. The ordinary Kneser construction and stars
supply the upper bound.
