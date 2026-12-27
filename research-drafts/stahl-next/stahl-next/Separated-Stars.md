# Restricting tricolored stars to diameter four

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Sufficient cube tests

In the [private active setting](Exclusive-Flags.md#three-sufficient-cube-inequalities),
each of the three sufficient cube inequalities there need only
hold for sets of stars of **diameter at most four**. Two more
options with the same restriction allow a smaller charge for
a single star.

Precisely, in the six-dimensional [matching cube](Matching-Squares.md#an-exact-projection)
let $m$ count marks and $F$ count flags. Let $A$ be any set of
vertices of diameter at most four with all incident edges marked
and none of them flagged. Each opposite vertex has a marked
incident edge. Write $e(A)$ for the number of edges within $A$.
Any one of the following five bounds would suffice for 90 misses
when every active miss has a private four-face.
$$
\begin{aligned}
                    m+F&\ge32+\tfrac75|A|,\\
            m+\tfrac45F&\ge32+\tfrac65|A|,\\
            m+\tfrac23F&\ge31+\tfrac53|A|,\\
            m+\tfrac45F&\ge32+|A|+\tfrac14e(A),\\
        m+\tfrac{17}{20}F&\ge32+|A|+\tfrac3{10}e(A).
\end{aligned}                                                    \tag{1}
$$
The [transverse price theorem](Transverse-Prices.md#result)
and [sparse flag theorem](Sparse-Flags.md#two-cube-bounds)
settle all five for $A$ empty.

## Distance five needs an isolated vertex

Use the [common-color construction](Tricolor-Price.md#one-common-color-and-the-incidence-bits)
and [remove flags at the full stars](Exclusive-Flags.md#which-rows-can-pay-for-a-flag)
for all blank transversals with tricolored complements.
Let $X$ be those blank transversals. They form an antipode-free
set. At each miss $C$ let $r(C)$ count the special vertices
of its exterior graph and $q(C)$ its isolated vertices
before any virtual labels are assigned.

For a pair $S,T\in X$ at distance five, write
$S=C+i$, $H=U\setminus S$ and $T=H-j+i$, where $i,j$ are
paired by the matching. Then $C$ is a retained miss with
omitted pair $ij$. In its exterior graph $i$ is special
because $H$ is tricolored and $j$ is isolated because $T$
is blank. These data recover the ordered pair $(S,T)$.
Thus if $d_5$ counts unordered pairs at distance five,
$$
           \frac{693}8\,\mathbb E d_5
                        \le \frac12\sum_C r(C)q(C).
$$
Indeed each indicated omission at a fixed miss occurs
with probability $8/693$. We only need inactive misses
in the sum, as a special vertex implies inactivity.

Remove one endpoint of each such pair, counting repeated
deletions only once, giving $A\subseteq X$ of diameter at
most four. A removed vertex has at most five neighbors in
$X$, since the sixth neighbor along the conflict direction
is the antipode of its partner. Each opposite marked witness
persists. By [transversal averaging](Tricolor-Price.md#a-weighted-cube-question),
for any $a,c\ge0$,
$$
 \frac{693}8\,\mathbb E\bigl(a|A|+c e(A)\bigr)
 \ge \sum_C\left(ar+c\binom r2-\tfrac12(a+5c)rq\right).
$$

## The five row bounds

For each line $m+\beta F\ge b+a|A|+ce(A)$ of (1), apply
[exclusive flag averaging](Exclusive-Flags.md#averaging)
if no odd private component already gives 90 misses. The
summand for each inactive miss becomes
$$
       w+\tfrac{\beta}2 h+t(z-p)-ar-c\binom r2
                              +\tfrac12(a+5c)rq .
$$
The maxima times the stated denominators are given by
the last five columns of the [row checker](tricolor_price.cpp)
with `-DFLAG_ROWS`. The only additional row statistic is $q$,
already used in assigning virtual singletons.

| Line | $t$ | Denominator | $r=0$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | $29/100$ | 300 | 2826 | 3043 | 2936 | 2840 | 2520 | 1900 | 780 | -1440 |
| 2 | $3/10$ | 30 | 270 | 295 | 302 | 302 | 276 | 220 | 114 | -102 |
| 3 | $2/5$ | 30 | 256 | 274 | 268 | 260 | 220 | 150 | 30 | -200 |
| 4 | $17/50$ | 600 | 5352 | 5996 | 6086 | 5950 | 5512 | 4079 | 750 | -4350 |
| 5 | $1/3$ | 120 | 1084 | 1215 | 1215 | 1172 | 1184 | 830 | 60 | -996 |

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -march=native -DFLAG_ROWS tricolor_price.cpp -o /tmp/tricolor_flags
leancap-run /tmp/tricolor_flags
~~~

In each line the normalized maximum $L$ satisfies
$89(21+L)<693 b/8$. This proves sufficiency.
