# At least 55 marked deficits

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

For nonnegative integral weights on twelve points with sum $w$,
take $w+3$ intersecting families of five-sets. Count a site $A$
once for each missing incidence against demand one plus its point
weight. The resulting multiset $D$ has **at least 55 occurrences**.

By [the 54 bound](Twelve-At-53.md#the-two-restrictions)
it suffices to exclude 54. A matching retains a site when
the site contains no matched pair. If the minimum retained
count is below twelve, [the layer comparisons and the structural
test](Twelve-Structure.md#nine-common-omissions-without-a-price-hypothesis)
already give 58. A minimum above twelve gives at least
[57](Thirteen-Cover.md#a-bound-for-thirteenfold-covers).
At a minimum of twelve the same structural test requires
at least ten common omissions on **every** matching retaining
twelve. We prove the opposite for any such abstract cover
of size 54.

## Sharing the incoming occurrences

Among matchings retaining twelve, called tight, choose $M$
minimizing its largest omission count $k$. Suppose $k\ge10$.
Use the [switch budget](Nine-Omissions.md#the-switch-budget)
with $L=54$. Call the most omitted edge $i$, the $k$ sites
omitting it the main list, and the remaining $b=12-k$ sites
the extras. Number the five ordinary edges from 0 through 4.

At every coordinate pair $uv$ either switch removes one
of the two sign-product classes among sites selecting both.
It admits the same $a_{uv}$ incoming occurrences. For the
larger class size $r_{uv}$ put $e_{uv}=a_{uv}-r_{uv}\ge0$.
From $4A=120+W+2\sum e_{uv}$ and
$24L\ge69\cdot12+12A+S$ we have

$$
 P+6\sum e_{uv}\le108,\qquad P=3W+S .
$$

The [projection onto five signs modulo reversal](Eight-Omissions.md#removing-repetitions-on-the-main-list)
gives $16a_x\le 12+P/3\le48$ for every class.
Thus no main class has more than three occurrences.

For an ordinary pair $uv$ consider only switches removing a
largest class and retaining more than $b$ main occurrences.
Let $t_{uv}$ be the largest number of main occurrences removed
by such a switch, or zero if none. Put $N=\#\{uv:t_{uv}>0\}$.

* If $t_{uv}>0$ then $t_{uv}\ge5$. Indeed if $z\le b$ extras
  select both coordinates, at least $(k-z)/2\ge4$ main
  occurrences are removed. Four requires $k=10,z=2$ and a
  tie at six. The other switch removes six main occurrences
  and retains four, so is also eligible.
* If $e_{uv}=0$ and $t_{uv}>0$ the result for that choice is
  tight. Only omission $i$ can reach $k$ since more than $b$
  main occurrences survive. Thus at least $t_{uv}$ incoming
  occurrences must omit $i$. Each has one full old edge, $u$
  or $v$, and empty edges $i$ and the other of $u,v$. It is
  incoming at exactly one ordinary pair and also at the central
  pair joining its full edge to $i$. This charges the required
  occurrences to two particular capacities without reuse across
  ordinary pairs.

## A necessary test without choosing the signs

Let $b_j$ count extras omitting $j$. Call $j$ forced if some
largest-class switch on $ij$ splits the $k+b_j$ occurrences
omitting $i$ or $j$ so that both new omission counts are below
$k$. All incoming occurrences meet both new edges. Hence
$e_{ij}\ge1$ for each forced $j$, since all unchanged omissions
together would have size at most $b$ in a tight result.

For an unforced $j$ one end of $j$ occurs at least $k-b_j$
times on the main list. Indeed choose any largest-class switch.
One new omission reaches $k$, and at most $b_j$ of its members
are extras. Consequently for two unforced coordinates $u,v$
the smaller main sign-product class has size at most $b_u+b_v$.
This condition can be read on reversal classes alone.

Try each possible forced set $F$ subject to this condition.
Write $d=|F|$, $T=\lfloor(108-P)/6\rfloor$ and

$$
 c_j=r_{ij}+\mathbf 1_{j\in F},\qquad n=N-T+d.
$$

Necessarily $d\le T$ and

$$
 \#\{uv:0<t_{uv}\le c_u+c_v\}\ge n,\qquad
 \sum_j c_j\ge 5n.
$$

To see this, from the $N$ positive rows delete each with
$e_{uv}>0$. On each central pair designate $c_j$ of its
incoming occurrences, leaving $e_{ij}-\mathbf1_{j\in F}$
undesignated. Delete any remaining row that uses even one
undesignated occurrence for its replacements. By the nonreuse
property, total deletions are at most $T-d$. Each remaining row
needs at least five distinct designated occurrences from its
two endpoints. This proves both tests even if the same site
occurs repeatedly.

## Finite check

The [checker](switch_capacities.cpp) fixes $i=5$ and uses the
[extra-list normalization](Eight-Omissions.md#the-finite-list-and-the-second-switch).
If nonempty, the extras start with an occurrence omitting
coordinate zero and selecting zero bits. Keep least lists
under the 48 operations permuting 1 through 4 and flipping
bit zero or leaving it alone. The main classes have bit four
fixed at zero and multiplicity at most three. All tests use
only pair and four-sign products and omission counts.

For speed, replace all $c_j$ by $r_{ij}+1$ in the row-count
test and take $n=N-T$ as a preliminary filter. No passing
list survives testing the forced sets.

| $k$ | Extra lists | Main multisets tried | $P\le108$ | Preliminary filter | Survivors |
|---:|---:|---:|---:|---:|---:|
| 12 | 1 | 10,003,396 | 1,571,908 | 140 | 0 |
| 11 | 1 | 5,095,376 | 46,382 | 0 | 0 |
| 10 | 18 | 43,503,408 | 1,641,046 | 4,226 | 0 |

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra switch_capacities.cpp -o /tmp/switch-capacities
leancap-run /tmp/switch-capacities
~~~

Therefore some tight matching has largest omission at most
nine. The signed budget there is at most 108, contradictory
to the required 168. This proves the marked bound.
