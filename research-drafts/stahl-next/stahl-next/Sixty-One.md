# Sixty-one marked deficits on twelve points

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

## The bound

Give twelve points nonnegative integer weights with sum $w$.
For any $w+3$ intersecting families of five-sets, write $b(Y)$
for the number of memberships of $Y$ and $e(Y)$ for its
point weight. Then
$$
                  L=\sum_{|Y|=5}(1+e(Y)-b(Y))_+\ge61 .
$$

Suppose $L\le60$. By the [small even excess bound](Low-Excess.md#results)
some perfect matching retains at most thirteen deficits,
with multiplicity. Retention means that no matched pair is
contained in the five-set. A minimum below twelve already
[gives 62](Layer-Prices.md#using-common-omissions-at-thirteen).
At minimum thirteen the [parity of opposite choices](Sixty-Deficits.md#the-parity-of-the-fifteen-partitions)
gives 61. Thus the minimum is twelve.

Call a matching retaining twelve tight. Choose one with
smallest maximum omission count $k$ among the tight matchings.
As in [the price proof at twelve](Sixty-Deficits.md#prices-at-twelve),
we have the entire list of twelve on this matching, including
all zeros on the other sites it retains. We price the $L-12$
occurrences outside these 192 sites. Write $h_j$ for the number
of known occurrences retained on a comparison matching and
omitting its edge $j$, and $h=\sum h_j$.

## Using the layer at thirteen

For **every** matching retaining thirteen, let $b$ be the
maximum omission count. At the main omission the list contains
at least $\max(6,17-b)$ distinct members of a single layer,
where a layer is the ten words at distance two from a center
on the other five axes. If $b=9$ each other omission count
is at most two.

This follows directly on the [four oriented files](Sixty-Deficits.md#all-oriented-lists-at-thirteen).
The [checker](twelve_one.py) verifies the layer bound on each
reduction with its own maximum. Completing the reduction can
only increase the layer intersection and the maximum, and
cannot change the main axis since its multiplicity is already
at least nine. At maximum nine the checker adds all possible
remaining occurrences to the largest other count. The counts
of reductions at maxima nine through thirteen are
$2843,9584,15563,25736,31676$. The sign enumeration uses the
local retained count and applies away from a minimum.

Thus for a comparison retaining thirteen with main edge $j$
we can try the three cases in the table. The last includes
maxima twelve and thirteen.

| Maximum | Required omissions $u$ | Distinct layer sites $v$ |
|---|---:|---:|
| 9 | 9 | 8 |
| 10 | 10 | 7 |
| at least 11 | 11 | 6 |

Require $h-h_j\le13-u$, and $h_l\le2$ for $l\ne j$ in the first
case. For some layer at $j$ at most $10-v$ of its sites may
be known zeros and at least $v-(13-h)$ distinct sites must
be known positives. If feasible, at least $(u-h_j)_+$ new
occurrences omit $j$. Using just the smallest feasible $u$
suffices for a lower bound.

## Eliminating whole classes of tight matchings

Use the [same row formula and orbit averaging](Sixty-Deficits.md#prices-at-twelve)
with these alternatives at thirteen and the original tests
at twelve. In particular a mixed twelve needs nine distinct
members of a layer. Each row of [integer data](twelve_one.txt)
gives the matching, target and price. The sum $B$ of lower
bounds and largest orbit mean $K$ of the summed prices give
$L\ge12+B/K$.

| $k$ | Cases | Rows | Least $12+B/K$ |
|---:|---:|---:|---:|
| 9 | 1 | 18 | $18956009840172/302400001397$ |
| 10 | 136 | 8,887 | $1907125945239/31500000397$ |
| 11 | 72 | 4,176 | $656765993292/10800000041$ |
| 12 | 39 | 778 | $216233328804/3600000029$ |
| 10, second step | 3 | 59 | $3024361861692/50400000443$ |

Every entry exceeds 60. The first 248 certificates leave
only four classes. If $k=10$, **any** tight matching with
maximum ten could have been chosen first. Every such list
therefore belongs to one of the three remaining classes with
maximum ten. They all contain a complete layer. For a mixed
comparison at twelve, if no full layer is consistent with the
known entries at $j$, it must then have at least eleven
omissions at $j$. The same test on known zeros and positives
uses $v=10$ and twelve in place of thirteen. This gives the
last line of the table.

## The single remaining class

We have $k=12$, so every tight matching is pure. Each could
have been chosen first, hence all have the following same
list up to signed permutations. With the common omission
last, the five-bit words are
$$
           0,3,5,6,9,10,12,15,17,18,20,23 .
$$
Permuting the five axes and flipping signs gives 80 images,
all simple. This allows charging individual new sites on a
comparison, even if the choice of main edge there is unknown.

Use the thirteen rows in [PRICES](twelve_one.py). A row
gives the matching index and base price $p$, followed by
surcharges $d_j$ by omission and $b_y$ by site (prefix x
and the twelve-bit site mask). Price every new occurrence
retained there at $p+d_j+b_y$. For the row take the least
of the following bounds over all possible cases.

* For fourteen or more take $(14-h)p$.
* For thirteen use the table above and
  $(13-h)p+(u-h_j)_+d_j$.
* For twelve try each possible main edge $j$ and each of the
  80 images on the other axes. Require that its restriction
  to the original 192 sites coincide exactly with the known
  survivors. For the resulting set $A$ of new sites use
  $(12-h)(p+d_j)+\sum_{y\in A}b_y$.

The sum is $B=4819049610$ and the maximum orbit mean is
$K=600000005/6$. Thus
$$
               L\ge 12+B/K=7222859544/120000001>60,
$$
the final contradiction.

## Replay

Use the seven input lists from [the replay at sixty](Sixty-Deficits.md#replay).
With assertions enabled run

~~~sh
leancap-run python3 -B twelve_one.py /tmp/marked-slack.lst /tmp/marked-equal.lst /tmp/marked-nine.lst /tmp/list-slack.lst /tmp/list-equal.lst /tmp/large-slack.lst /tmp/large-equal.lst
~~~

The checker takes the signed permutation images of each
certified input out of the set still to cover. It checks the
whole-layer condition on every remaining input with maximum
ten before using that improvement. It requires the final orbit
to exhaust the remaining inputs. All charges and comparisons
are exact. The next total to test is 61, with possible minima
twelve, thirteen and fourteen.
