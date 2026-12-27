# The eleventh loss cannot destroy a layer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bounds

On the five-sets of twelve points take nonnegative integer point
weights of sum $W$. Let $D$ count positive deficits from $W+3$
intersecting families against demand $1+e(S)$, with one occurrence
per missing incidence at $S$. For any perfect matching $M$, retain
the sites containing none of its edges.

**If at most eleven occurrences are retained, they include a
layer.** That is, omit a single edge of $M$ and designate one end
of each of the other five edges. All ten choices taking exactly
two designated ends and one end of each of these five edges
are losses. The possible extra occurrence can repeat a site.

Consequently
$$
                              |D|\ge52.
$$
Indeed at minimum twelve use the
[twelvefold covering bound](Matching-52.md#an-abstract-covering-theorem)
and at minimum ten or eleven use
[the two successive comparisons](Layer-Return.md#using-the-change-twice),
which actually give **53**. These are exhaustive by the
[matching theorem](ten-losses.md#theorem). No assumption on the
support or magnitudes of the weights enters the bound.

## Why the relaxation preserves a whole layer

Use the [normalizations and equations (1)–(4)](ten-losses.md#choosing-the-residual-sign)
with $R=11$, $B=35$. In particular $16-R=5>0$, every $u_x>0$,
and the positive costs of the signs used are between 2 and 27.
At most thirteen such signs are used. As there, the nonlinear
part of their sum determines the nonlinear part of $H$.
All signed coordinates and point weights can then be handled
by the six net payments $S_i$.

Write $N$ for the number of positive-cost signs.
The [direction calculation](ten-losses.md#paying-the-directions)
gives caps $v_e=D_e-1\pm T_iH$ on the 32 edges in direction
$i$, of common parity with the payment there. Here $D_e$
counts these signs changing on the edge. We have
$$
           \sum_i S_i=N-3,\qquad
           \ell_e=(v_e-S_i)_+/2.
$$
Each $\ell_e$ is a lower bound on the loss at that particular
site. The choice of sign convention on opposite edges only
complements the whole layer.

Set $v_i^*=\max_{e\parallel i}v_e$. If a payment is above
$v_i^*$, reduce it by two and add two to a payment below its
own maximum. Such a recipient exists since the checker
verifies $3-N+\sum_i v_i^*>0$ on every surviving collection.
The donor still has zero losses throughout its direction.
In the receiving direction at least one loss disappears
and no loss increases. Repeat until every payment is at most
its maximum. Thus the reduced vector of losses is contained
**site by site** in the original one. This inclusion matters
with an extra loss, when optimality of the original payments
cannot be assumed.

It now suffices to inspect **all** nonnegative reductions
$r_i=(v_i^*-S_i)/2$ with
$$
 \sum_i r_i=(3-N+\sum_i v_i^*)/2,\qquad
 \sum_i\sum_{e\parallel i}\big(r_i-(v_i^*-v_e)/2\big)_+\le11.
$$
Each direction costs at least $r_i$. The
[enumeration](ten_equality.hpp) tries every reduction from zero
through the remaining limit, stopping at the first excess since
the cost is nondecreasing. It marks the support of the resulting
losses separately in each direction. For each direction try
every five-bit origin, testing for all ten strings at distance
two. These are exactly the layers, by designating the ends
opposite the origin. This test uses the support even when some
site has multiplicity two. A layer in this support survives both
the payment adjustment and the passage to actual deficits.

## Replay

Use GNU C++17 with assertions on. The
[checker](ten_losses.cpp) shares the sign and magnitude search
with the nine-loss exclusion and the
[spread test](Matching-46.md#pruning-by-the-spread-in-each-direction)
with the ten-loss classification. For the spread test replace
$34-C$ there by $35-C$. The greedy minimum only rejects costs
above eleven. Every surviving collection goes to the full
enumeration just described.

~~~sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra -DMATCHING_ELEVEN \
    ten_losses.cpp -o /tmp/matching-eleven
leancap-run /tmp/matching-eleven
~~~

| Step | Count |
|---|---:|
| Favorable initial signs | 11,647 |
| Pairs tested and passed | 392,646,497 and 128,898,072 |
| Residual sign orbits | 12,400 |
| Targets with zero, one and two increments | 12,400, 2,514 and 930 |
| Targets with more increments | 0 |
| Columns before and after the norm test | 267,607,291 and 199,038,657 |
| Search nodes | 15,525,895,910 |
| Exact vector sums | 5,526,702 |
| Sums tested for spread | 1,218,230 |
| Prefixes rejected by spread | 5,405,011 |
| Allocations after restoration | 264,264,689 |
| Surviving collections and admissible reductions | 3,375 and 3,375 |
| Reductions without a layer | 0 |

The first run used a multimap for the final summand and tested
the ten required sites directly. The compact replay stores one
linked list per bucket, checks the entire modular index and
compares all 32 entries of the payment vector. It recomputes
that vector outside a cached prefix. Every group occurs once
in its bucket, and the order within buckets is immaterial.
The layer check uses one 64-bit support mask per direction with
that direction's bit fixed at zero. Among the 32 possible sites
exactly ten have distance two from a given origin.

For the packed counts, thirteen changes fit in four bits.
The magnitude search checks $L(h)<18\min_x u_x$ in the notation
of [equation (3)](ten-losses.md#enumerating-the-signs-and-magnitudes),
so at most eight increments are possible even before the
remaining filters. Hence $|T_iH|\le17$ and the shifted caps
$v_e+32$ lie in $[14,61]$. The largest shifted cap in each
direction is at least 31 by antipodal pairing. It can drop by
at most 22 during the greedy test.
