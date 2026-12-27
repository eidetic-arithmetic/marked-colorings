# An omission shared by nine of thirteen deficits

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Take any [marked deficit multiset](Thirteen-Deficits.md#the-bound)
on twelve points, allowing arbitrary nonnegative integer weights.
On **every** matching retaining thirteen occurrences, at least
nine of them omit one common edge. If the largest omission count
is nine, then at least eight distinct members of one
[layer](Layer-Prices.md#the-result) occur there and each other
edge is omitted at most twice.

Two consequences use the total $L$.

1. If the minimum retained count is thirteen and some tight
   matching has largest omission nine, then **$L\ge61$**.
2. If the minimum is thirteen, then **$L\ge59$**. Indeed
   [through 58 there is a tight matching with maximum at most nine](Thirteen-Switches.md#two-bounds-for-arbitrary-multisets).

Together with [the retention cutoff](Witt-Period.md#six-and-fourteen)
and [low-list prices](Layer-Prices.md#the-result) this leaves
only minimum twelve at total 58.

## A search independent of the global price

Fix a matching retaining thirteen with largest omission $k\le9$.
Use the [odd signs, payments and local loss identity](Thirteen-Deficits.md#necessary-conditions)
on this matching. The multiset on the matching is fixed. No
minimization over matchings is needed. Choose, among feasible
sign and payment descriptions of the same allowed losses and
the same $H$, one minimizing $C$ and then the sum of the
squares of the individual costs. The
[connected disagreement argument](Thirteen-Deficits.md#splitting-a-sign-while-preserving-all-site-bounds)
now applies **also in the presence of slack**. A splitting
preserves the site inequalities, the total payment equation and
the parities. It either decreases $C$ or strictly decreases the
secondary sum. The relaxed description suffices throughout.

Run the [sign checker](thirteen_equal.cpp) with both listing
options separately. Use the same 68,030 residual sign orbits,
magnitude search and stabilizers as in the
[equality enumeration](Thirteen-Deficits.md#the-equality-enumeration).
Disable the preliminary support check and the final price cap.
The two runs differ as follows.

* At $C+j(H)=37$ use the full available cost, the
  [direction tests](Thirteen-Deficits.md#restoring-the-changes-in-the-six-directions)
  and the exact losses. Omit the single active direction case,
  since then all thirteen losses would share an omission.
* Below equality put $C_*=36-j(H)$. With only one direction of
  nonzero averages there are at least four losses outside that
  direction. On each such opposite pair at least half the sum
  of its losses consumes slack. So in that case set
  $C_*=35-j(H)$. For every $2\le c\le C_*$ use target
  $(c,Ac-q_h\cdot H,q_H)$ if the gap is nonnegative.
  The [table of possible initial signs](Thirteen-Deficits.md#leaving-the-largest-gap-to-the-end)
  computed at $C_*$ works simultaneously for every such $c$.
  The cost limit $c-2$, half-gap limit and norm budget on the
  other signs all increase with $c$. A last sign outside this
  table has gap above half the **largest** gap, except that the
  case of just one sign is always tested directly. The suffix
  bounds use the actual cost remaining. No order condition is
  imposed on a last sign recovered outside the table.

In the slack run expand variants using the
[spread bound](Matching-46.md#pruning-by-the-spread-in-each-direction) with allowance thirteen and
[enumerate the payment reductions](thirteen_lists.hpp) as in
[the original slack check](Thirteen-Deficits.md#excluding-spare-sign-budget).
These give lower bounds site by site, so we must also consider
any completions up to thirteen. In both runs keep the
[orientations](Fifty-Seven.md#checking-the-two-local-conditions-for-marked-deficits)
with one common antipodal reversal. All tests are invariant
under the signed permutations used in the search.

## What the lists give

The [list checker](thirteen_structure.py) checks the following
statements directly on the outputs. Write $P=3W+S$ for the
[signed price](Simultaneous-Pairings.md#the-signed-counts).

* All reductions have maximum omission nine. The only short
  ones have length twelve, omission sizes $9,1,1,1$ after
  dropping zeros, nine distinct layer members and
  $(P,W,S)=(168,36,60)$. A completion obeying $k\le9$
  preserves the nine members and has no other omission over two.
* All full reductions have at least eight distinct layer members
  and no other omission over two. For $P<143$ the only prices
  are 87 and 135, both with nine distinct layer members.

This proves the structural assertions. In particular the test
for a short list concerns the completed list even when its last
site is a second copy.

## When this matching is tight

Suppose the minimum is thirteen and a tight matching has $k=9$.
It minimizes $k$ by the structure just proved. Suppose $L\le60$.
Use the [switch notation](Thirteen-Switches.md#how-many-central-switches-must-cost-extra)
with main omission $i$, central excesses $e_{ij}$ and total
excess $E$. Thus
$$
             P+6E\le153,\qquad 4A=130+W+2E .
$$
Each sign of a whole layer splits four to six. With eight
members the minority has size at least two. Hence each ordinary
edge $j$ omitted by fewer than two extras forces $e_{ij}\ge1$.
There are at least three such edges, since only four extras
are present. This excludes $P\ge143$.

With nine members of a layer all five central pairs are forced,
since each sign occurs at least three times. This excludes
$P=135$. For a short reduction one more site decreases $W$
by at most ten and $S$ by at most fifteen. Thus $P\ge123$,
forcing $P=123$, $W=26$ and $E=5$. But then $130+W+2E$ is
not divisible by four.

At price 87 the checker gives $W=24$, so $E$ is odd and at
most eleven. The five central capacities $r_{ij}$ in increasing
order are $1,1,2,2,2$. The ten
[ordinary requirements](Thirteen-Switches.md#an-ordinary-switch-and-two-charges)
are $3,3,3,5,5,5,5,5,5,6$. Indeed the checker tries each
largest-class removal and whenever no other omission could
reach nine it counts the main members removed. All five
central pairs being forced, at most $11-5=6$ ordinary rows
can be discarded. The four smallest requirements sum to
fourteen, greater than $8+5$ designated central replacements.
This contradiction proves the claimed lower bound.

## Replay

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DLIST_SLACK thirteen_equal.cpp -o /tmp/list-slack
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DLIST_EQUAL thirteen_equal.cpp -o /tmp/list-equal
leancap-run sh -c '/tmp/list-slack 2>/tmp/list-slack.lst'
leancap-run sh -c '/tmp/list-equal 2>/tmp/list-equal.lst'
python3 -B thirteen_structure.py /tmp/list-slack.lst /tmp/list-equal.lst
~~~

| Stage | Below equality | Equality |
|---|---:|---:|
| Targets at zero, one, two, three increments | 31,632 / 10,263 / 2,282 / 5 | 68,030 / 40,870 / 6,076 / 201 |
| Targets searched | 38,341 | 98,815 |
| Initial signs before filters | 9,191,213 | 32,414,533 |
| Initial signs after filters | 4,703,603 | 17,065,732 |
| Nodes | 59,109,251 | 390,518,750 |
| Exact sums | 5,321,890 | 31,432,085 |
| Allocations | 239,860,668 | 1,459 |
| Lists | 1,384 | 1,459 |
| Short | 483 | 0 |
| Full with eight layer members | 198 | 236 |
| Full with nine at price 87 | 29 | 48 |
| Full with nine at price 135 | 41 | 0 |
| Full with nine at higher price | 633 | 1,175 |

Multiplicities in this table count visits. No independence or
inequivalence of the reported lists is required.
