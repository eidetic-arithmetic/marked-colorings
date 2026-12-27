# Marked deficits exceed the optimum for abstract covers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## At least 53 deficits

Give the twelve points nonnegative integer weights totaling $W$.
For $W+3$ intersecting families of five-sets, count deficits
from demand one plus the point weight of the site. Thus each
site $S$ covered by $b(S)$ families contributes
$(1+e(S)-b(S))_+$, with $e(S)$ the sum of the
weights on $S$. **The total deficit is at least 53.**
This separates color deficits from [abstract covers of the
perfect matchings](Cycle-Cover.md#construction), for which 52
sites suffice to retain at least twelve on every matching.

Indeed [the eleven-loss result](Eleven-Deficits.md#the-bounds)
gives at least 52, and at least 53 if any matching retains
at most eleven losses. Retention means containing no matched
pair. Suppose then that there are 52 deficits and every
matching retains at least twelve. The average retained count
is $52\cdot8/33<13$. Choose a matching retaining exactly twelve
and minimizing the maximum omission among those matchings, as in
[the eight-omission theorem](Eight-Omissions.md#the-conclusion).

Thus the following three tests are necessary for the twelve
retained losses, with multiplicities. Use $P=3W(F)+S(F)$
from [simultaneous switches](Simultaneous-Pairings.md#the-signed-counts),
where $W(F)$ is a signed count independent of the point weights.

* Every omission count is at most eight.
* $P\le60$.
* If some count is eight then $P=36$.

Call a list passing these tests eligible. They are unchanged
by replacing **any individual site** by its opposite since
the signed products have even degree. The [two replays](#replay) below
test eligibility on all possible sign data. Neither leaves an
eligible list. This excludes total deficit 52.

## Splitting at equality in the sign budget

Use the [odd signs, normalizations and nonlinear equations](ten-losses.md#choosing-the-residual-sign)
with the first six-cube coordinate numbered zero. Remove the
signed coordinate colors as in [the payment argument](ten-losses.md#paying-the-directions).
Let $N$ positive-cost signs remain, of total cost $C$. Their
change count on an edge in direction $i$ is $D_e$, constant
across opposite edges. The six payments satisfy $\sum_i S_i=N-3$.

On each of the 96 opposite edge pairs write
$$
 t_e=|T_iH(e)|,\qquad r_e=(D_e-1-S_i+t_e)/2.
$$
Ordering the two losses $a_e,b_e$ by putting the larger
**cap** first, we have $a_e\ge r_e$, $b_e\ge r_e-t_e$.
Both losses are nonnegative. The $r_e$ are integers by the
[cap parity argument](ten-losses.md#paying-the-directions).
Since the sum of the changes on these pairs is $16N+2C$ and
$\sum t_e=2j(H)$, we get
$$
 \sum r_e=C+j(H)-24,\qquad
 \sum(a_e+b_e-r_e)=36-C-j(H).                                  \tag{1}
$$
All summands on the left of the second equality are nonnegative
integers. This splits the search into $C+j(H)=36$ and
$C+j(H)\le35$.

### Equality

Each pair satisfies
$$
               0\le r_e=a_e\le t_e,\qquad b_e=0.               \tag{2}
$$
In every direction some $r_e$ vanishes since there are sixteen
pairs in that direction. Thus
$$
                 1+S_i=\min_{e\parallel i}(D_e+t_e)
                     \ \ge\ \max_{e\parallel i}(D_e-t_e).
$$
The checker obtains all six payments directly and checks their
sum. The eligibility test can use either orientation in (2).
Before listing columns at any target with gap allowance above
6,400, it first tries (2) alone. In a fixed order of pairs
with positive $t_e$, choose the next pair used, with any
positive multiplicity through $t_e$ respecting the count caps.
Stop at the first eligible list. Only complete exhaustion can
reject the target. The threshold affects speed alone.

### Slack

Use the [enumeration of all payment reductions](Eleven-Deficits.md#why-the-relaxation-preserves-a-whole-layer)
with a total loss allowance of twelve, regardless of the smaller
sign budget. The program checks the sum of the six maximum caps
is greater than $N-3$. Lower a payment above its maximum by two
and increase a payment below its maximum by two until none
exceeds its maximum. No loss lower bound increases. Thus the
reduced list is contained in the actual one, direction by
direction and site by site.

The greedy price test first discards minimum prices above
twelve. For the other collections try all reductions from
the six maxima in steps of two, with prescribed total and
at most eight losses in each direction. Each step in a
direction costs at least one and the prices are nondecreasing.
The checker requires every resulting list of cost at most
twelve to cost **exactly twelve**, so that no losses can be
added in passing back to the original list.

### One direction of nonzero averages

Suppose $t_e=0$ outside one direction $i$. There are at least
four losses outside it. At any such pair $a_e,b_e\ge r_e$,
so $a_e+b_e\le2(a_e+b_e-r_e)$. If the total slack in (1) were
at most two, it would be exactly two, all outside $i$. There
would be exactly four outside losses, with $a_e=b_e=r_e$ on
each outside pair. The eight losses omitting $i$ force $P=36$.

View the four extras as two opposite pairs, possibly repeated.
In the [projection with a filled sign](Eight-Omissions.md#removing-repetitions-on-the-main-list)
each such pair contributes one unit to each of two classes.
Thus some class is empty. By equation (2) there, with $P/3=12$,
all $w_{ij}=0$ and every class has mass at most $3/2$.
To cancel the products involving $i$, both opposite pairs
must omit the same $j$. Otherwise one pair alone contributes
$\pm2$ to a product involving the other's omission. Orient both
representatives to agree at $i$. Their signs on the other four
selected coordinates have to be opposite. They therefore give
the same two classes after filling $j$ and projecting modulo
reversal, a contradiction. Hence $C+j(H)\le33$ in this case.
The slack replay reduces the available cost by two accordingly.

## Enumerating exact totals

The [shared search](loss_search.hpp) uses the
[sign and magnitude enumeration](ten-losses.md#enumerating-the-signs-and-magnitudes)
and the [nonlinear sum test](ten-losses.md#matching-the-nonlinear-part)
with $R=12$ at equality and $R=11$ for slack. The parameter
$R$ in these steps controls only the bound $24+R$ on $C+j(H)$.
Both still have $16-R>0$. The checker bounds the initial gap by
strictly less than $64\min u_x$, so the increment count is at
most 31. At each target passing the gap and cost tests it checks
at most three increments. Consequently $t_e\le7$. At most
fourteen positive-cost signs occur. Their packed changes fit in
four bits. The caps shifted by 32 in the slack replay lie in
$[24,52]$, with maximum at least 31 in each direction. A greedy
test with price at most twelve lowers any maximum by at most 24.

For a fixed target the allowed sum of gaps at **exact** cost
$c$ is $Ac-q_h\cdot H$, with equality required by the vector
sum. At budget equality take just $c=36-j(H)$. With slack try
every $c$ from two through the cost allowance with nonnegative
required gap. The single-column list and norm bound may use
the largest allowance throughout.

Group columns as before into blocks of common cost and gap.
Order the blocks by increasing number of distinct indices,
keeping each block contiguous. This leaves large blocks for
the one-term lookup. The symmetry test works in any fixed
block order because the transformations fix the target and
preserve the two defining numbers of each block.

Process the blocks backwards. For each cost and gap record
the largest possible first block of a nondecreasing sequence
with exactly those totals. Start with the empty sequence after
all blocks at $(0,0)$. For block $b$ add its cost and gap to
each reachable pair of totals, writing $b$ only in previously
empty entries. Process costs in increasing order to allow
repetition. The recorded first block is maximal since all later
blocks have already been considered.

At each node try every admissible single-term finish by modular
index and exact vector comparison. A longer continuation may
start with a block only if the two remaining totals after its
subtraction admit a first block at least as large. Cache these
options for each pair of totals. Use the current minimum group
index also within the first block. Every exact sum is restored
to actual signs using [the spread test](Matching-46.md#pruning-by-the-spread-in-each-direction)
with bound $4(36-C)$ **in both runs**, since both allow twelve
losses. The last test on the restored sign collection is (2)
or the full payment reduction above.

## Replay

Compile the [checker](twelve_deficits.cpp) with assertions on.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra twelve_deficits.cpp -o /tmp/upper12
leancap-run /tmp/upper12
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DRELAXED_TWELVE twelve_deficits.cpp -o /tmp/lower12
leancap-run /tmp/lower12
~~~

On `deadf4741` both runs completed with assertions enabled.

| Quantity | Equality | Slack |
|---|---:|---:|
| Sign orbits | 33,888 | 12,400 |
| Targets with one increment | 10,228 | 2,514 |
| Targets with two increments | 2,237 | 930 |
| Targets with three increments | 5 | 0 |
| Generated columns | 352,598,978 | 207,468,519 |
| After norm test | 334,484,234 | 149,237,565 |
| Search nodes | 1,643,321,523 | 764,858,718 |
| Exact sums | 10,053,721 | 4,812,481 |
| Allocations | 399,741,548 | 238,039,176 |
| Lists reaching the final omission test | 3,931 | 0 |
| With every omission at most eight | 0 | 0 |
| Eligible lists | 0 | 0 |

Of the 172 equality targets receiving the preliminary support
test, 130 closed there, with 7,529,312,200 complete lists
tested in total. The 3,931 lists in the table count only the
subsequent payment test. The signed count restrictions matter
in the support test and in the single-direction argument. The
zero in the last two rows does not drop those hypotheses.
