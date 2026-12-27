# Cycles completing seven pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On fourteen points a cyclic order makes all of $a$ prescribed
five-sets and $q$ prescribed four-sets unstable whenever
$$
                       a+3q\le23 .
$$
In particular five intersecting families miss **at least 24**
five-sets, since Schrijver's theorem requires six families on the
stable sites of any cycle. A shorter calculation suffices for
$a+3q\le20$.

Here and below unstable means containing two consecutive points.
In addition to the $a$ sites and $q$ four-sets, one can prescribe
an internal edge of a pair or a triple under the following rules.

| Additional set | Expected cost at most |
|---|---:|
| None | $(336a+1120q)/1001$ |
| Pair | $(16a+48q)/33$ |
| Triple | $(40a+128q)/99$ |

Each condition works if the displayed bound is **strictly below
eight**, or seven for the shorter calculation.

## Completing a perfect matching

First choose a perfect matching and discard all prescriptions it
hits. A retained five-set costs one and a retained four-set costs
two. For **total cost at most seven**, all retained prescriptions
can be hit by a cycle containing the matching.

Use [the same search](cycle-cover.md#covering-all-completions)
as on thirteen points. Run `leancap-run bash replay-cycle-cover.sh 7`,
or change the argument to `6` for the shorter result at cost six.
The switch `SEVEN_PAIRS` in [the checker](cycle_cover.cpp)
changes the following data.

* The fourteen points use the old six pairs and the pair $12,13$.
  Start at 12 immediately after 13. Use all $6!$ orders and $2^6$
  orientations of the six intervening blocks, for 46080 cycles
  with the reversal already fixed.
* The 672 possible retained five-sets each remain stable on
  13440 cycles. The 560 possible four-sets each remain stable
  on 24192. Use all seven pairs in the symmetry test.

The counts of prefixes, starting with the root and stopping at
the last nonempty level, are as follows.

| Budget | Prefixes |
|---|---|
| 6 | 1, 2, 33, 1019, 5900 |
| 7 | 1, 2, 36, 1950, 142536, 870249, 6 |

No cover of all completions exists at either budget.

## Choosing the matching

A uniform matching on $n$ points retains a $k$-set with probability
$R(n,k)=2^k\binom{n/2}k/\binom nk$. Use $n=14$ for the first
row of the table. For a pair or triple start with a uniformly
chosen internal edge, then pair the remaining twelve uniformly.
An edge hitting a $k$-set twice leaves zero cost, once gives
retention probability $R(12,k-1)$ and otherwise gives $R(12,k)$.
Maximizing over the intersection size gives the two stated
bounds after including the cost per retained prescription.

For $q=0$ use the first row. Otherwise sample a uniform matching
conditioned on hitting one four-set. The [internal edge
count](cycle-cover.md#pairing-first) applies with fourteen points
instead of thirteen with a free point. If a $k$-set meets the
four-set $r$ times, its conditional probability of retention is
$$
\frac{
  (r(4-r)R(12,k-1)+\binom{4-r}2R(12,k))/13
  -c_r R(10,k-r)/(13\cdot11)
}{1-R(14,4)},
\qquad (c_0,c_1,c_2,c_3,c_4)=(3,3,2,0,0).
$$
Here $c_r$ counts the internal perfect matchings of the four-set
avoiding a pair in the $k$-set. The maximum is $160/441$ for
$k=5$ and $38/63$ for $k=4$. Thus the expected remaining cost
is at most
$$
                  \frac{160a+532(q-1)}{441}.
$$
For $a+3q\le23$ this is at most $(3148+52\cdot7)/441<8$.
For $a+3q\le20$ it is at most $(2668+52\cdot6)/441<7$.
Integrality gives the matching in both cases.

## Inserting a fifteenth point

Any **fourteen five-sets on fifteen points** can be made unstable.
Choose a point in at most four of them, by averaging. Erase the
point from each set. The resulting cost $a+3q$ is at most 22.
Take the cycle on fourteen and designate one witnessing edge per
prescription. Insert the erased point on an undesignated edge
if there is one. Otherwise all fourteen edges have been designated
exactly once. When the erased point occurred, insert it in the
edge designated for one of the shortened sets. The two new edges
both hit the original set.

If the erased point did not occur, the first row of the table
gives expected cost $14\cdot336/1001<5$. Use a matching leaving at
most four prescriptions. At most eleven edges need designation,
the seven matching edges and one per remaining prescription.
