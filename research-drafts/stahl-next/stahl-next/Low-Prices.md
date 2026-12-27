# Four comparisons around a ten-loss layer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two bounds at 58

Let $D$ be a multiset of five-sets on twelve points. A matching
retains an occurrence if the site contains no matched edge.
Suppose that at each perfect matching retaining at most eleven
occurrences the retained list contains a [layer](Two-Returns.md#at-least-54-if-a-matching-retains-at-most-eleven).
Write $m$ for the minimum retained count.

* If $m=10$, then **$|D|\ge58$**.
* If $m=11$, the same bound holds provided each matching
  retaining twelve has at least nine of those occurrences
  omitting one common edge.

The layer hypothesis holds for [marked deficits](Eleven-Deficits.md#the-bounds).
Only the second assertion uses any hypothesis about twelve.
The proof allows repeated sites. It uses four comparison
matchings up to symmetry in the first case, and at most 64
in each case of the second.

## A price for each additional site and omission

Take a minimizing matching $M$ with known retained list $H$.
Label its layer as in [the three averages](Matching-48.md#three-averages-around-a-layer).
Thus $M$ pairs $j$ with $j+5$ for $0\le j<5$ and pairs
10 with 11. Take all ten transversals on the first five
pairs with exactly two points below five. At eleven add
one further occurrence $e$, possibly repeating a layer member.
The group permuting the five oriented pairs and swapping
the two spare points has order 240. The orbit of $e$ is
specified by its number of points below five and its number
of spare points. For each case use the subgroup $G$ fixing
the chosen extra site, or the full group at ten.

At a comparison matching $X$, let $r$ members of $H$ be
retained, counting multiplicity. Write $f_i$ for the number
of those omitting edge $i$ of $X$, numbering the listed edges
from zero. The unknown occurrences all lie outside the cube
of $M$. Give each such site retained by $X$ price

$$
                  p + u_s + d_{i(s)},
$$

where $p>0$, $u_s,d_i\ge0$ and $i(s)$ is the omitted edge of
$X$. All other unknown sites pay zero. Put $a=11$ at ten
and $a=12$ at eleven. The following alternatives give lower
bounds on the price of all unknown occurrences at $X$.
Take the minimum of the applicable expressions.

1. At least $a+1$ are retained in all. The unknown occurrences
   pay at least $p(a+1-r)$.
2. At most eleven are retained. For each layer $F$ of $X$,
   its part $B$ retained by $M$ must lie in $H$. Subtracting
   one occurrence of each of these sites leaves $r-|B|\le1$
   known occurrences. Thus the price is at least
   $$
      p(10+\max\{m-10,r-|B|\}-r)
         +\sum_{s\in F\setminus B}(u_s+d_{i(s)}).
   $$
   Try all $6\cdot32$ layers satisfying these tests.
3. If $a=12$ and exactly twelve are retained, try each edge
   $i$ with $r-f_i\le3$. Making at least nine omissions there
   costs at least
   $$
                p(12-r)+d_i(9-f_i)_+.
   $$

Call the resulting bound $B_X$. Add the translates of each
price inequality over $G$. Every unknown occurrence in a site
orbit $O$ now pays

$$
 K_O=\frac{|G|}{|O|}\sum_{s\in O}\ \sum_{X\text{ retaining } s}
                   (p_X+u_{X,s}+d_{X,i(s)}) .
$$

Indeed the same number of group elements send any given orbit
member to each other member. Write $K=\max_O K_O$ and
$B=|G|\sum_X B_X$. Then $(|D|-m)K\ge B$.

## Exact comparisons

The [price file](low_prices.txt) uses hexadecimal point labels.
Each header gives the extra site or a dash, then $a$ and the
required number of common omissions when relevant. Each row
gives six pairs in succession, the basic price, and any
additional prices on sites or omissions, prefixed by S or D
respectively. The [checker](low_prices.py) uses only integers.
It gives the following excesses over total 57.

| Extra type | Comparisons | $B-(57-m)K$ |
|---|---:|---:|
| None | 4 | 979,440 |
| $(0,0)$ | 5 | 7,364,608 |
| $(1,0)$ | 15 | 4,630,632 |
| $(2,0)$ | 11 | 5,506,808 |
| $(3,0)$ | 11 | 5,497,292 |
| $(4,0)$ | 12 | 4,627,040 |
| $(5,0)$ | 5 | 7,373,048 |
| $(0,1)$ | 17 | 2,973,360 |
| $(1,1)$ | 53 | 1,113,924 |
| $(2,1)$ | 64 | 955,456 |
| $(3,1)$ | 50 | 1,114,102 |
| $(4,1)$ | 14 | 2,972,844 |

Every row is strictly positive. Run `python3 -B low_prices.py`
here with assertions enabled. For discovery one can maximize
the total of the lower bounds with $K\le |G|$, listing one
matching per orbit and imposing every applicable upper bound
on each $B_X$. Scale the prices by 100,000 and round. The
integer proof recomputes the minima and maximum from scratch.
