# What twelve retained marked deficits must look like

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Nine common omissions without a price hypothesis

In the [marked deficit problem](Eleven-Deficits.md#the-bounds)
with arbitrary nonnegative integral point weights, take **any**
perfect matching retaining exactly twelve deficits. Count the
omissions of its six edges with multiplicity. Then either

* some edge is omitted at least ten times, or
* the sorted omission counts are $(0,0,1,1,1,9)$, and the
  [signed counts](Simultaneous-Pairings.md#the-signed-counts)
  give $W=36$, $S=60$, hence $P=3W+S=168$.

In particular, when the minimum retained count is at most
eleven, there are [at least 58 deficits](Low-Prices.md#two-bounds-at-58).
Indeed ten is the [minimum possible](ten-losses.md#theorem)
and each of these low lists contains a
[layer](Eleven-Deficits.md#the-bounds). The hypothesis needed
at twelve for the eleven case now follows without any global
upper bound. If the minimum is twelve instead and the total is
less than 57, **every tight matching has at least ten common
omissions**. In fact $P\le24|D|-99\cdot12<168$ by
[simultaneous comparison](Simultaneous-Pairings.md#the-signed-counts).

## Testing the unrestricted price

Suppose the largest omission count is at most nine.
Use the same [sign-budget split](Twelve-Deficits.md#splitting-at-equality-in-the-sign-budget)
and [two units of slack for one active direction](Twelve-At-53.md#the-changes-in-the-sign-test).
The latter uses only the three outside losses. In particular it
holds whether or not the matching is minimizing.

In the equality pass remove **all** signed price restrictions
from the preliminary support test. Try each list of twelve in
the available edge capacities subject only to the nine bound,
stopping at the first feasible list for that preliminary test.
When the test finds none the target is impossible. Otherwise
use the full sign enumeration and payment test, just as when
the preliminary test is skipped. The slack pass checks every
componentwise lower bound from a payment reduction with total
at most twelve and counts at most nine per direction. Each has
total exactly twelve, so there is no room for an extra site.
Both passes check the second alternative above on every resulting
list within the nine bound. All its data are invariant under
reversing any one site on its five selected coordinates.

## Replay

Use [the shared sign checker](twelve_deficits.cpp) with assertions
enabled. The structural option takes precedence over the earlier
price options.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DSTRUCTURAL_TWELVE -DRELAXED_TWELVE twelve_deficits.cpp -o /tmp/structural-slack
leancap-run /tmp/structural-slack
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DSTRUCTURAL_TWELVE twelve_deficits.cpp -o /tmp/structural-equal
leancap-run /tmp/structural-equal
~~~

| Run | Orbits | Nodes | Sums | Allocations | Reductions | Within nine | Violations |
|---|---:|---:|---:|---:|---:|---:|---:|
| Slack | 12,400 | 904,917,745 | 4,927,002 | 241,917,778 | 210 | 210 | 0 |
| Equality | 33,888 | 20,446,461,568 | 40,583,741 | 1,754,904,827 | 10,903 | 1,483 | 0 |

The equality pass used 172 preliminary tests and closed one
target there. Counts are search outputs, not counts of distinct
marked colorings. The first equality run logged the actual sites
and recomputed the price from them. All 1,483 lists have the
stated counts and price. The shared checker makes the test
directly in the final inspection.
