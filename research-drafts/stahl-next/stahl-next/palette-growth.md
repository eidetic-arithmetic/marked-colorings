# Growth of the palette under point addition

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a coloring of the five-sets of $N\ge12$ points giving disjoint
sets different colors, if every deletion of a point leaves at most
$N-6$ colors, then **the whole ground sees at most $N-5$**.

In particular, suppose every $m-3$ points of an $m$-set see at most
$m-8$ colors. Here are upper bounds after fewer deletions.

| Ground | $m-2$ points | $m-1$ points | All $m$ points |
|---|---:|---:|---:|
| $m\ge14$ | $m-7$ | $m-6$ | $m-5$ |
| $m=12,13$ | $m-6$ | $m-4$ | $m-1$ |

The first row applies the theorem three times. The second row uses
only small integer counts below. These bounds allow the
[alternating-pair argument](rainbow-pairs.md#theorem) with no
restriction on the initial number of colors.

## Common points of a color

Write $r=N-6+t$ for the number of colors used and suppose $t\ge2$.
The core of a color is the intersection of all five-sets with that
color. Each point belongs to at least $t$ cores, since those are
exactly the colors lost by deleting the point. Let $H$ be the
number of cores of size at least three. Thus
$$
                  tN\le\sum_c |I_c|\le 2r+3H
$$
where $I_c$ is the core of color $c$.

We can suppress a color on the stable five-sets of a cycle by
making two points of its core consecutive. Schrijver requires at
least $N-8$ colors on those stable sets. We use the following
special cases of the [linear forest lemma](five.md#a-general-cycle-lemma).

* Any four cores of size at least three can be suppressed together.
* So can four such cores and one more of size at least two. Process
  a pair first and four triples next. When handling the first triple,
  reserve its step to avoid crossing the cut of the last triple.
  Then at most three edges cross the last cut.
* Six five-point cores can be suppressed together, by the direct
  cut test at every step.

If $t\ge3$, we have $H\ge t+4$ except possibly at $N=12,t=3$.
Indeed for $H\le t+3$ the upper bound minus $tN$ is at most
$(2-t)N+5t-3\le0$. Equality requires $H=6$ five-point cores,
which can all be suppressed while $r-(N-8)=5$.

Delete any one point, thereby suppressing $h\ge t$ colors.
At least $t+4-h$ of the large cores remain intact. If this number
is positive it is at most four, and we can suppress that many
more on the remaining $N-1$ points. Either way there are at most
$r-(t+4)=N-10$ colors left, one too few.

## Two colors lost at every point

Now $t=2$ and $r=N-4$. Only four colors can be suppressed. Thus
$H\le4$, and if $H=4$ all remaining cores have size at most one.
In this case
$$
                     2N\le20+N-8.
$$
Equality at $N=12$ requires four singleton cores and four colors
on just one five-set each. The eight points avoiding the singleton
cores cannot be covered.

For $H\le3$, the core sum forces $H=3$, with no empty cores and
at most one singleton core, since $2r+9=2N+1$. Drop that singleton
point if present. On the remaining $s\ge11$ points choose a pair
in each core disjoint from the dropped point. This gives a graph
with at most $s-4$ edges in which every five-set contains an edge.
Yet it has an independent set of size at least
$$
                    \frac{s^2}{3s-8}>4
$$
by the degree bound (take the vertices preceding all their
neighbors in a random order). This proves the theorem.

## Two smaller starting orders

For a coloring on $N$ points with deletion bound $L$ and $r$ colors,
let $a,b,c,d,e,f$ count the cores of sizes zero through five in order.
We have
$$
         5a+4b+3c+2d+e\le5r-N(r-L).
$$
Delete the points of all singleton cores, padding to $b$ deletions.
On the remaining $s=N-b$ points each empty-core color has at most
$$
 A=\min\left\{\binom{N-1}4-\binom{N-6}4+1,
 \quad\begin{cases}\binom{s-1}4 & s\ge10,\\
                   \binom s5 & s<10\end{cases}\right\}
$$
members, by Hilton–Milner on the original ground and
Erdős–Ko–Rado on the restriction. So
$$
              \binom s5\le aA+c\binom{s-2}3+d\binom{s-3}2+e(s-4)+f.
$$
The table gives the minimum left side minus right side for $r$
starting at the indicated threshold, with $a+\cdots+f=r$.
It is positive throughout.

| $N$ | $L$ | First excluded $r$ | Minimum gap |
|---:|---:|---:|---:|
| 10 | 4 | 7 | 116 |
| 11 | 6 | 9 | 16 |
| 12 | 8 | 12 | 115 |
| 11 | 5 | 8 | 190 |
| 12 | 7 | 10 | 26 |
| 13 | 9 | 13 | 190 |

Run `python3 -B palette_growth.py`. The [calculation](palette_growth.py)
stops at $r\le NL/(N-5)$ and takes $e$ as large as allowed for fixed
$r,a,b,c,d$. In each group of three rows the deletion bound of the
next row is one less than the preceding excluded threshold.
