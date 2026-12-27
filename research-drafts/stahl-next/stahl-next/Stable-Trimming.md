# Stable trimming of a graph to bounded degree

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Application to moving errors](Trimmed-Fitting.md)

## Fractional weights

Fix a finite simple graph on a fixed vertex set with maximum
degree at most $n$, and $1\le T\le n$. Put $L=\log(2n)$.
There is a relabeling-equivariant rule giving weights
$0<w_{uv}\le1$ on its edges with the following properties.

* Every weighted degree is at most $2T$. An edge whose
  endpoints both have degree at most $T$ has weight one.
* For any two input graphs $G,H$ of the indicated degree
  bound, extend their weights $w,w'$ by zero on missing
  edges. Then
  $$
   \sum_{uv}|w_{uv}-w'_{uv}|
     \le (1+4L)
      \left(\sum_{G\setminus H}w_{uv}
                 +\sum_{H\setminus G}w'_{uv}\right).             \tag{1}
  $$
  Edges in these sums are unordered. In particular the
  sensitivity only charges the **weighted** mass of the
  changes of the input.

To construct the rule, minimize over $x_v\ge0$ the function
$$
       \sum_{uv\in G}\exp(-x_u-x_v)
                  +T\sum_v\left(x_v+\frac{x_v^2}{2L}\right).
$$
It is coercive and strictly convex. Take
$w_{uv}=\exp(-x_u-x_v)$ on $G$. Write $d_v$ for the
weighted degree. At the minimum
$$
     d_v\le T(1+x_v/L)
               \quad\text{with equality if }x_v>0 .
$$
When $x_v>0$, $T\le d_v\le n\exp(-x_v)$, so $x_v\le L$
and $d_v\le2T$. At a vertex of ordinary degree at most $T$,
$x_v>0$ is impossible. This proves the first property.

## A first-moment sensitivity estimate

Use $x,x'$ for the two minimizers and put $z=x-x'$.
The optimality conditions give
$$
   \frac{T}{L}\sum_v|z_v|
       \le \sum_v\operatorname{sign}(z_v)(d_v-d'_v),
$$
since the larger of two unequal potentials is positive.
For a common edge $uv$ the contribution on the right is
$$
    \big(\operatorname{sign}(z_u)+\operatorname{sign}(z_v)\big)
                              (w_{uv}-w'_{uv})\le0 .
$$
Indeed opposite nonzero signs cancel, and otherwise
the exponential decreases in the sum. Each edge belonging
to just one graph contributes at most twice its weight.
If $R$ is the parenthesis in (1), this proves
$\sum_v|z_v|\le 2LR/T$.

To estimate common-edge differences without paying for
the ordinary degrees, interpolate potentials linearly.
At every intermediate time the exponential weights on
common edges are bounded by the linear interpolation of
the original weights by convexity, so their degrees are
at most $2T$. Integrating the absolute derivatives gives
$$
        \sum_{G\cap H}|w_{uv}-w'_{uv}|
                  \le 2T\sum_v|z_v|\le4LR.
$$
This is (1).

Consequently a single uniform threshold in $[1/2,1]$,
retaining edges with weight at least the threshold, gives
maximum degree at most $4T$ and retains every edge whose
two endpoints have ordinary degree at most $T$.
The same threshold on two graphs gives expected symmetric
difference at most twice the left side of (1).
