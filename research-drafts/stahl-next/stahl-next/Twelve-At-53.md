# At least 54 marked deficits

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The two restrictions

Give twelve points nonnegative integral weights of sum $W$.
With $W+3$ intersecting families of five-sets count each
missing incidence against demand $1+e(S)$, where $e(S)$ is
the weight on $S$. **At least 54 incidences are missing.**

The [earlier lower bound](Twelve-Deficits.md#at-least-53-deficits)
is 53. Suppose equality holds.

If any perfect matching retains at most eleven occurrences,
[the two-return theorem](Two-Returns.md#at-least-54-if-a-matching-retains-at-most-eleven)
already gives 54. Otherwise
[charging an incoming occurrence at two switches](Nine-Omissions.md#a-nine-omission-bound-at-53)
supplies a matching retaining twelve with the following properties.

* At most nine occurrences omit any one edge.
* The [signed counts](Simultaneous-Pairings.md#the-signed-counts)
  of the retained multiset satisfy $3W(F)+S(F)\le84$.

Both conditions are invariant under reversing any individual
site on its five coordinates.

## The changes in the sign test

Use the [split at equality and the enumeration of exact costs
and gaps](Twelve-Deficits.md#splitting-at-equality-in-the-sign-budget).
In the preliminary support test and the final eligibility test
use exactly the two restrictions above. The slack replay now
tries all reductions with at most nine losses in each direction.
The same assertion checks that any complete such reduction
with at most twelve losses must have exactly twelve.

With just one direction of nonzero averages, at least three
losses lie outside it. On each outside pair $a_e,b_e\ge r_e$
in [the slack identity](Twelve-Deficits.md#splitting-at-equality-in-the-sign-budget).
Hence $a_e+b_e-r_e\ge(a_e+b_e)/2$, and the total slack is
an integer at least two. Thus $C+j(H)\le34$ in this case.
We use no restriction on the price when one omission has size
eight. The earlier three-unit saving with a single active
direction is also unnecessary here.

## Replay

Use [the shared checker](twelve_deficits.cpp) with assertions
enabled. Omit `-DNINE_OMISSIONS` for the earlier 52 test.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DNINE_OMISSIONS -DRELAXED_TWELVE twelve_deficits.cpp -o /tmp/slack53
leancap-run /tmp/slack53
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DNINE_OMISSIONS twelve_deficits.cpp -o /tmp/equal53
leancap-run /tmp/equal53
~~~

The two passes on the source of `7a4df4c06` gave the following
counts. The equality pass first used 172 preliminary support
tests, closing 35 before the column search.

| Run | Sign orbits | Nodes | Exact sums | Allocations | Reductions | Within nine | Survivors |
|---|---:|---:|---:|---:|---:|---:|---:|
| Slack | 12,400 | 904,917,745 | 4,927,002 | 241,917,778 | 210 | 210 | 0 |
| Equality | 33,888 | 3,815,092,582 | 19,063,348 | 836,266,113 | 8,707 | 1,399 | 0 |

Thus every list reaching the final price test violates the
bound of 84. These two passes exhaust the sign budget at
twelve retained deficits. Combined with the low-count case,
this excludes total 53 and proves the assertion.
