# Sixty marked deficits

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

## The result

Give twelve points arbitrary nonnegative integer weights of
total $w$. Take $w+3$ intersecting families of five-sets.
Write $e(Y)$ for the weight in $Y$, $b(Y)$ for the number of
memberships of $Y$, and
$$
                 L=\sum_{|Y|=5}(1+e(Y)-b(Y))_+ .
$$
Then **$L\ge60$**. More precisely, let $m$ be the minimum
number of these deficits retained by a perfect matching.
Retention counts occurrences, keeping each five-set containing
no matched pair. We have

* $m\le11$ implies [$L\ge62$](Layer-Prices.md#using-common-omissions-at-thirteen),
* $m=12$ implies [$L\ge60$](#prices-at-twelve),
* $m=13$ implies [$L\ge61$](#the-parity-of-the-fifteen-partitions),
* $m\ge14$ implies [$L\ge60$](Witt-Period.md#six-and-fourteen).

For either of the middle cases fix a tight matching (one
attaining $m$) minimizing the largest omission count $k$ among
all tight matchings. Each retained occurrence omits one of
the six edges. The most frequently omitted edge $i$ is unique
by the local bounds below. Call these $k$ occurrences main.

## Prices at twelve

Suppose $m=12$. On the chosen matching we know the entire
list, including multiplicities and zeros on its 192 sites.
Of the remaining 600 sites we know only their total $L-12$.
Price these using comparisons with other matchings.

On a comparison matching let $h_j$ known occurrences omit
edge $j$ and $h=\sum h_j$. For each possible new total $t$
below fourteen and each possible main edge $j$, record a lower
bound $d$ on the number of **new** occurrences omitting $j$.
Keep all applicable alternatives.

* At thirteen we need $h-h_j\le4$ and may use
  $d=(9-h_j)_+$, by [nine common omissions](Thirteen-Structure.md#the-result).
* At a pure twelve we need $h=h_j$ and use $d=12-h_j$.
* At a mixed twelve we need $k\le11$, $h-h_j\le12-k$ and
  use $d=(k-h_j)_+$ by minimality of $k$. Also
  [nine distinct members of a layer](Layer-Prices.md#the-oriented-lists)
  occur at $j$. A layer consists of all ten sign words at
  distance two from a fixed word on the five other edges.
  At most one layer site can be a known zero. At least $h-3$
  **distinct** layer sites must already be present, since
  at most $12-h$ can be new. Keep the alternative only if
  some layer passes both tests.

A row of the [certificate](twelve_sixty.txt) specifies a
comparison matching, target $q\in\{12,13,14\}$ and positive
integer price $p$. Charge $p$ on each new retained occurrence.
For each $j$ add a surcharge on new occurrences omitting $j$
equal to
$$
                     \max_{(t,j,d):\,t<q} (q-t)p/d,
$$
using zero for an empty maximum. Reject the certificate if
any denominator in this maximum is zero. Thus at least
$(q-h)p$ is collected at every possible total, including those
at least $q$. The [checker](twelve_sixty.py) scales by the
least common multiple of $1,\ldots,12$ for exact arithmetic.

Let $B$ be the sum of these lower bounds and $K$ the maximum
of the summed site prices after averaging over the stabilizer
of the original list in signed coordinate permutations.
Each transformed inequality is valid with the same $B$, hence
$(L-12)K\ge B$. The results give $B>47K$ throughout.

| $k$ | Cases | Comparisons | Least $12+B/K$ |
|---:|---:|---:|---:|
| 9 | 1 | 21 | $1126599357651/18900000113$ |
| 10 | 139 | 8,742 | $9913040035692/168000003901$ |
| 11 | 72 | 4,278 | $40898891275842/693000010291$ |
| 12 | 40 | 875 | $3505044618762/59400000269$ |

Here all the [oriented inputs](Twelve-At-57.md#replay) are
used without any price cutoff. Move the main edge of each
full list to the last coordinate. Each short list contains
a whole layer, so include every multiset of two additions to
a standard layer. This gives 19,316 distinct inputs before
the final symmetry test. The lines beginning with F give the
twelve codes $64i+x$ as in the [earlier check](Twelve-At-57.md#replay).
The checker deletes every image under the $5!$ permutations of
the other axes and all 64 sign flips and requires that nothing
remain. It uses the same recursive order of matchings as there.
The weights can be found by linear programming, adding violated
comparison rows and using their dual prices. Only the displayed
integer data enter the proof.

## All oriented lists at thirteen

Now take $m=13$. Use the [two sign enumerations](Thirteen-Structure.md#a-search-independent-of-the-global-price)
for reductions with maximum omission at most nine. Repeat both
with the omission limit raised to thirteen, listing only those
with maximum above nine. This restores the case of one active
direction at equality, and below equality uses $C_*=36-j(H)$
regardless of the number of active directions. These are the
only changes to the mathematical search. In particular neither
a price bound nor any preliminary support restriction is used.

To see why the original searches suffice for small reductions
even inside a completion with larger maximum, suppose one
direction alone is active. Let $a$ be the length of a reduction
with maximum at most nine. Its losses outside that direction
cost at least $(a-9)/2$ in slack, and the additional $13-a$
unused losses cost one each. Thus the slack is at least two.
This justifies the original restriction also in that case.

| Stage for the enlarged runs | Below equality | Equality |
|---|---:|---:|
| Targets searched | 38,341 | 98,816 |
| Initial signs before filters | 9,892,413 | 34,686,573 |
| Initial signs after filters | 4,943,683 | 17,494,804 |
| Nodes | 74,824,866 | 464,105,793 |
| Exact sums | 6,256,314 | 36,583,808 |
| Allocations | 256,272,534 | 10,489 |
| Reductions before the reporting filter | 74,913 | 10,489 |
| Listed above nine | 73,529 | 9,030 |

Use every length-thirteen list. Append any of the 192 sites to
each length-twelve list (483 from the small runs and 9,066
from the large ones). All 1,162 shorter reductions contain
a full layer. For these it suffices to test the standard layer
with each of the $\binom{194}3$ multisets of three sites.
All these operations allow repetitions.

## Switches with the actual signs

Use the [two charges on incoming occurrences](Thirteen-Switches.md#an-ordinary-switch-and-two-charges).
For a coordinate pair $u,v$ let $r_{uv}$ be the larger removal
count and $r_{uv}+e_{uv}$ the common incoming count.
Put $E=\sum e_{uv}$. On the complete list compute
$P=3W+S$ from the [signed counts](Simultaneous-Pairings.md#the-signed-counts).
The switch and simultaneous bounds give
$$
       130+W+2E\equiv0\pmod4,\qquad P+6E\le24L-99\cdot13.
$$
At a central pair $i,j$, let $m_j$ be the minority count
on the actual main signs at $j$ and $b_j$ the number of extras
omitting $j$. Count one forced positive excess if $m_j>b_j$
or, in a tie of the two removals, if $2m_j>b_j$.
This is the [central test](Thirteen-Switches.md#how-many-central-switches-must-cost-extra)
at the particular orientations present. Denote the number
forced by $d$. At an ordinary pair $u,v$ compute the required
number $t_{uv}$ of main replacements if $e_{uv}=0$ as in
[the ordinary test](Thirteen-Switches.md#an-ordinary-switch-and-two-charges).
These tests apply since $k\ge9$ and $2(13-k)<k$.

Find the least $T\ge d$ satisfying the congruence for $E$ and
such that the smallest $\max(0,10-T+d)$ requirements have
sum at most $\sum_j r_{ij}+d$. Then $E\ge T$. The
[checker](thirteen_sixty.cpp) gives the following counts with
repetition.

| $k$ | Lists tested | Least $P+6T$ | At 153 |
|---:|---:|---:|---:|
| 9 | 79,640 | 165 | 0 |
| 10 | 868,563 | 161 | 0 |
| 11 | 881,450 | 153 | 3,255 |
| 12 | 1,064,146 | 153 | 697 |
| 13 | 212,444 | 153 | 60,895 |

At $L\le60$ the upper bound is 153. Hence equality holds,
$L=60$ and $E=T$. In every equality row the checker finds
$$
     P=63,\qquad T=15,\qquad d=5,\qquad
     \max_j r_{ij}\le1,\qquad \min_{u,v\ne i}t_{uv}\ge5.
$$

## The parity of the fifteen partitions

First determine the possible excesses. Start with one unit
on each coordinate pair. A **move** takes a unit from an ordinary
pair $u,v$ to one of the central pairs $i,u$ or $i,v$.
The actual excesses are obtained by zero, one or two moves
whose source pairs are disjoint.

Indeed designate $r_{ij}+1\le2$ incoming occurrences at
each central pair, possible since $d=5$. Each of the $z$
ordinary pairs with zero excess requires five or more main
replacements. Such a replacement enters also at a central
pair at one of its endpoints, and serves only one ordinary
pair. At most four of the replacements were designated.
Thus there must be at least $z$ additional central occurrences.
The total excess is at least $(10-z)+(5+z)=15$, already
equality. Consequently every zero uses exactly one additional
occurrence and all four possible designations at its endpoints.
Two zeros cannot share an endpoint. All other ordinary pairs
have excess one, proving the description.

For each partition $G$ into three coordinate pairs, put
$$
 \delta_G=26-\frac{13-\sigma_G}{2}
             -\sum_{uv\in G}(r_{uv}+1).
$$
Use a minimizing pair of opposite sign choices in the
[simultaneous comparison](Simultaneous-Pairings.md#proof-by-two-opposite-choices).
Equality in the sum forces both new counts to be thirteen.
The old survivors on these two choices total $(13-\sigma_G)/2$.
An occurrence having one full old edge survives once if the
full edge is coupled to an empty one and zero times otherwise.
These occurrences therefore contribute $\sum_{uv\in G}(r_{uv}+e_{uv})$.
An occurrence with two full old edges survives both choices
or neither. Thus
$$
                 \delta_G\equiv\sum_{uv\in G}(e_{uv}-1)\pmod2.
$$

Group the fifteen partitions by their central pair.
For every equality row, the checker computes the numbers of
odd $\delta_G$ in the five groups of three. In increasing
order they are **$0,0,2,2,2$**. With no moves all are zero.
With one move all three partitions through its target are
toggled, since its source meets the target. With two moves
write the disjoint sources as $uv,xy$ and the targets as
$iu,ix$. In the group through $iv$, neither central target
occurs, the source $uv$ cannot occur, and exactly one of the
three partitions contains $xy$. That group has count one.
Every possibility contradicts the computed counts. This
proves $L\ge61$ when $m=13$.

## Replay

Generate the [three inputs at twelve](Twelve-At-57.md#replay)
and the [two smaller inputs at thirteen](Thirteen-Structure.md#replay).
With assertions enabled run

~~~sh
leancap-run python3 -B twelve_sixty.py /tmp/marked-slack.lst /tmp/marked-equal.lst /tmp/marked-nine.lst
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DLIST_LARGE -DLIST_SLACK thirteen_equal.cpp -o /tmp/large-slack
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DLIST_LARGE -DLIST_EQUAL thirteen_equal.cpp -o /tmp/large-equal
leancap-run sh -c '/tmp/large-slack 2>/tmp/large-slack.lst'
leancap-run sh -c '/tmp/large-equal 2>/tmp/large-equal.lst'
g++ -std=c++17 -O3 -march=native -Wall -Wextra thirteen_sixty.cpp -o /tmp/thirteen-sixty
leancap-run /tmp/thirteen-sixty /tmp/list-slack.lst /tmp/list-equal.lst /tmp/large-slack.lst /tmp/large-equal.lst
~~~

For the next bound the only candidates at total 60 are minimum
twelve and minimum fourteen, since the [fifteenfold bound](Witt-Period.md#fifteen-is-exact)
is 65.
