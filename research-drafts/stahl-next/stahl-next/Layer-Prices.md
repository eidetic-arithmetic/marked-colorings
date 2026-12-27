# A mixed list of twelve has nine members of one layer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Consider the [marked deficit multiset](Thirteen-Deficits.md#the-bound)
of $w+3$ intersecting families of five-sets on twelve points,
with arbitrary nonnegative integral weights of sum $w$. Write
$L$ for its size with multiplicity. Then

* On **any** perfect matching retaining exactly twelve deficits,
  either all omit one edge or nine **distinct** retained sites
  lie in a common layer.
* If **any** matching retains exactly ten deficits, then
  **$L\ge62$**.
* If one retains exactly eleven, then **$L\ge62$** as well,
  using [the structure at thirteen](#using-common-omissions-at-thirteen).
  The proof through twelve alone gives 60.

There is no minimization or price hypothesis in the first
assertion. A matching retains a five-set containing no matched
pair. Such a site omits one edge and selects one end of each of
the five other edges. A layer fixes the omitted edge and takes
the ten words at Hamming distance two from one specified word.

## The oriented lists

Use the [three lists before the comparison prices](Twelve-At-57.md#replay).
The [two larger runs](Fifty-Seven.md#checking-the-two-local-conditions-for-marked-deficits)
take every payment reduction below equality and every list at
equality with maximum omission at least ten. The third run
covers the other lists at equality. None requires the matching
to be minimizing. In particular, keep the lists regardless of
their signed price.

Choose a most omitted edge and count the largest intersection
of the **support** there with the 32 layers. A reduction of
length below twelve always contains a whole layer, which
persists after adding any missing losses. For a complete list
with two or more different omissions, this intersection always
has size at least nine. Permuting the axes and flipping ends
preserves these tests, including the global reversal used in
the output. Here are the [integer checks](layer_prices.py).

| Source | Short with ten | Mixed with at least nine | All twelve at one omission |
|---|---:|---:|---:|
| Below equality | 3,404 | 5,624 | 18,785 |
| Equality, maximum at least ten | 0 | 4,481 | 7,897 |
| Equality, maximum at most nine | 0 | 1,483 | 0 |

## Four comparisons at ten

The [low-list theorem](Eleven-Deficits.md#the-bounds) forces a
whole layer at ten and eleven. Take a matching $M$ retaining
ten and label its pairs $(2i,2i+1)$ for $0\le i<6$ so the known
layer omits pair five and uses exactly two odd ends. Every
other occurrence is outside the 192 sites retained by $M$.

At a comparison matching $X$ write $h$ for the number of known
occurrences retained and $h_j$ for those omitting edge $j$.
Any site retained by both matchings and absent from the old
list is forbidden. Give each new occurrence retained by $X$
price $p+d_j+u_y$ at site $y$ omitting edge $j$, where all
three terms are nonnegative. Take the minimum of the applicable
bounds below, using zero for unspecified surcharges.

* At least thirteen retained gives $(13-h)p$.
* At twelve, try each $j$ with $h-h_j\le3$. It is necessary
  that $h=h_j$ or some layer there uses at most one forbidden
  site and contains at least $h-3$ distinct known sites. In
  fact a pure list has $h=h_j$, and a mixed list needs nine
  members with only $12-h$ places still available. The charge
  is at least $(12-h)p+(9-h_j)_+d_j$.
* At ten or eleven try each layer containing no forbidden
  site and at least $h-1$ known sites. If it contains $a$
  known sites, at least $10-a$ must be added. Charge their full
  prices. The remaining $h-a$ known occurrences are outside
  those ten chosen members, so $h-a\le1$.

List matchings starting at zero by pairing the first unused
point with each available partner in increasing order, then
recursing. Number their edges from zero in order of creation.
The site number is the sum of $2^i$ over its points.

| $X$ | $h$ | $p$ | Omission surcharge | Site surcharges | Minimum |
|---:|---:|---:|---|---|---:|
| 1 | 10 | 3 | | | 9 |
| 6 | 4 | 78 | $d_5=16$ | $u_{214}=141$ | 702 |
| 31 | 4 | 32 | | | 288 |
| 976 | 2 | 47 | $d_4=7$ | $u_{563}=81,\ u_{572}=88,\ u_{2140}=6$ | 517 |

Average these four inequalities together over the permutations
of the five oriented pairs and the two permutations of the
spare pair. The lower bound stays $1516$. Among the sixteen
orbits of outside sites the largest mean price is $594/20$,
attained on the orbit of site 171. Thus
$$
               \frac{297}{10}(L-10)\ge1516>51\cdot\frac{297}{10}.
$$
This proves the second assertion.

## A layer plus one occurrence

If a matching retains eleven, a matching retaining ten already
gives 62. Otherwise the minimum is eleven. Choose an eleven-list,
normalize the layer as above, and allow the extra to repeat any
site. Its orbit under the same 240 operations is determined by
whether it omits the spare pair and by the number of odd ends
used on the first five pairs. If it omits the spare, the code
of a representative is $320+2^r-1$ with $0\le r\le5$. Otherwise
omit pair four and take $256+2^r-1$ with $0\le r\le4$. Here a
site with omission $i$ and odd-end mask $x$ is coded $64i+x$.

Use the same tests with $h$ and $h_j$ counting **occurrences**
of the eleven-list and the layer intersections still counting
distinct sites. For a whole layer with $a$ distinct known sites,
charge $(11-h)p$ plus the omission and site surcharges of its
$10-a$ new members. This allows the extra to be a second copy
of a layer member. It is safe because $h-a\le1$ and the new
matching must retain at least eleven.

The [integer weights](layer_prices.txt) group the comparisons
by extra code after the letter F. A row gives the matching
index and base price, then positive surcharges keyed by edge
number or by the letter x followed by site number in the
twelve-point mask convention. Average over the subgroup fixing
the extra site. If $B$ is the sum of lower bounds and $K$ the
largest mean price on a site orbit, then $(L-11)K\ge B$.

| Extra | Rows | $B$ | $K$ |
|---:|---:|---:|---:|
| 320 | 6 | 48053404 | 5000002/5 |
| 321 | 13 | 48747595 | 3000002/3 |
| 323 | 17 | 49893967 | 1000002 |
| 327 | 17 | 49835146 | 12000007/12 |
| 335 | 13 | 48801484 | 4000001/4 |
| 351 | 6 | 48120535 | 9999999/10 |
| 256 | 17 | 48784832 | 12000007/12 |
| 257 | 39 | 49395598 | 1000001 |
| 259 | 57 | 49987216 | 4000007/4 |
| 263 | 45 | 49335296 | 3000005/3 |
| 271 | 16 | 48770056 | 4000001/4 |

The least $11+B/K$ is $21090503/357143>59$. Thus a list of
eleven forces $L\ge60$. Only the supplied integer weights enter
the verification. To find such prices, put a variable on the
lower bound at each comparison, impose every applicable upper
bound from the three tests and maximize their sum subject to
$K\le1$. Then scale and round the prices and recompute all
charges exactly.

## Using common omissions at thirteen

For a matching retaining eleven, one can now go two units
further. Use the [structure on every matching retaining thirteen](Thirteen-Structure.md#the-result).
The structural part of that proof uses only the local sign
budget. It is valid even when the minimum is eleven.

Keep the same cases at eleven and twelve. Replace the single
case of thirteen or more by the following alternatives.

* At thirteen some edge $j$ has at least nine omissions. Thus
  $h-h_j\le4$, and the price is at least
  $(13-h)p+(9-h_j)_+d_j$. Minimize over all such edges.
* At fourteen or more the price is at least $(14-h)p$.

The [second file](layer_thirteen.txt) uses the same encoding
and has 231 rows.

| Extra | Rows | $B$ | $K$ |
|---:|---:|---:|---:|
| 320 | 5 | 50619735 | 1000000 |
| 321 | 13 | 50044784 | 2000001/2 |
| 323 | 18 | 50759398 | 4000003/4 |
| 327 | 20 | 50748578 | 2000003/2 |
| 335 | 11 | 50102848 | 4000003/4 |
| 351 | 5 | 50671173 | 6000001/6 |
| 256 | 15 | 50671125 | 12000001/12 |
| 257 | 40 | 51085864 | 1000001 |
| 259 | 49 | 51484540 | 2000005/2 |
| 263 | 41 | 51054121 | 3000002/3 |
| 271 | 14 | 50669239 | 2000001/2 |

The least $11+B/K$ is $122089579/2000001>61$, at code 321.
Thus **any matching retaining at most eleven forces at least
62 marked deficits**.

## Replay

Generate the [first two files](Fifty-Seven.md#replay) and the
[third file](Twelve-At-57.md#replay) with assertions enabled.
From this directory run

~~~sh
leancap-run python3 -B layer_prices.py /tmp/marked-slack.lst /tmp/marked-equal.lst /tmp/marked-nine.lst
~~~
