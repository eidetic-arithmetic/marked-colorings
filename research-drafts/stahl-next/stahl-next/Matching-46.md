# Ten losses form a layer, and a full saving costs at least 46

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The two bounds

Give twelve points arbitrary nonnegative integer weights of sum
$W$. On five-sets $S$ take demand $1+e(S)$, where $e(S)$ is the
weight of $S$. Use $W+3$ intersecting families, counting repeated
families separately. The **sum of the positive deficits is at
least 46**. This improves [the abstract cover bound](Matching-44.md#theorem)
by using the structure forced by colors at equality.

In fact, fix any perfect matching and retain only the sets meeting
each pair at most once. There are at least ten losses there by the
[matching theorem](ten-losses.md#theorem). If there are exactly
ten, they are **distinct**. They all omit the same pair. Orient
each of the other five pairs appropriately. The losses are exactly
the ten transversals on those pairs choosing the second point
**twice**. The proof of this assertion uses a finite integer
[calculation](#replaying-the-equality-test), independent of the
weights. First we give the deduction of 46.

## A charge on triples

Let $D$ be the multiset of losses, of size $L\le45$ for a
contradiction. A matching is tight if it retains exactly ten.
Each five-set survives $7\cdot6\cdot5\cdot4\cdot3=2520$
matchings, since we can choose distinct partners outside it and
then the last pair is forced. Thus the number $J$ of tight
matchings satisfies
$$
           J\ge 11\cdot10395-2520L\ge945.                       \tag{1}
$$
In a tight matching any two retained sets meet in one or three
points. Their binary choices on the five pairs differ in four
or two positions, respectively.

For three distinct such sets charge the reciprocal of the number
of matchings for which they can all be transversals on the same
five pairs. This charge ignores any other losses, so the total
charged to each unordered triple across tight matchings is at
most one.

To compute it, read the three membership bits at each point. The
omitted pair has two copies of $000$. All other pairs join
opposite strings. Write $q_0$ for the number of $000,111$ pairs
and $q_i$ for the number of pairs for which the $i$-th set is
different from both others, $1\le i\le3$. These numbers are
intrinsic to the triple. They sum to five and the distances are
$q_i+q_j$. The number of matchings is
$$
                       \binom{q_0+2}2\prod_{i=0}^3 q_i!
$$
by choosing the omitted pair and then bijections of opposite
strings. Up to permutation this gives

| Distances | $(q_0;q_1,q_2,q_3)$ | Charge |
|---|---|---|
| $2,2,2$ | $(2;1,1,1)$ | $1/12$ |
| $2,2,4$ | $(1;2,2,0)$ | $1/12$ |
| $2,4,4$ | $(0;3,1,1)$ | $1/6$ |

Three distances four would require six pairs. On the layer of
ten sets each has three others at distance four, from the three
ways of choosing a disjoint two-subset. Thus $10\binom32=30$
triples have two distances four. Each tight matching pays
$$
                     \binom{10}3/12+30/12=25/2.                 \tag{2}
$$

## There are too few eligible triples

Enlarge the distinct support of $D$ arbitrarily to 45 five-sets.
Let $E$ count their unordered pairs with **even** intersection.
For distance $i=5-|A\cap B|$ put
$$
 Q_j(i)=\frac{\sum_t(-1)^t\binom jt
                \binom{5-j}{i-t}\binom{7-j}{i-t}}
                  {\binom5i\binom7i}.
$$
This kernel is positive semidefinite. Take $j$ random disjoint
ordered pairs of points and multiply the $j$ differences of
their membership indicators in $A$. Take the Gram matrix of
these functions of the pairs and normalize its diagonal to one.
Given that $A$ separates every pair, a uniform set at distance
$i$ must reverse both memberships on $t$ pairs and keep the
others intact to contribute. The remaining deletions and
insertions give the two last binomial factors. Symmetry gives
the formula for every $A,B$.

On distances $0$ through $5$, the kernel
$35Q_1+1120Q_3+3500Q_4$ takes values
$$
                       4655,\ 83,\ -169,\ 155,\ -169,\ 155 .
$$
Summing all entries gives
$0\le45\cdot4655-2\cdot169\binom{45}2+2\cdot324E$,
so $E\ge194$. Each such pair excludes 43 triples and each
excluded triple has at most three such pairs. Therefore
$$
          \frac{25}2J\le\binom{45}3-\frac{43\cdot194}3
                   =\frac{34228}3<\frac{25}2\cdot945 ,
$$
contrary to (1). This argument also works when losses have
multiplicity, since only distinct triples occur in (2).

## Replaying the equality test

Use the normalization, budget, equations (1)–(4), index and
[exhaustion of nonlinear signs](ten-losses.md#matching-the-nonlinear-part)
of the ten-loss proof with $R=10$ and $B=34$. All identities
there are unchanged. In particular $u_x>0$. Positive costs
are between two and 26, so at most thirteen signs remain.
Four bits per edge suffice. In [the same program](ten_losses.cpp)
the flag below normalizes the sign of the residual immediately
when storing an admissible slope. Taking maxima commutes with
this normalization. The program also uses the same stabilizer
test through more levels of the search.

### Pruning by the spread in each direction

Here is an optional speedup implemented in [the spread test](ten_spread.hpp).
Write $C$ for the sum of the costs of the $N$ selected signs.
Recall the [caps and direction payments](ten-losses.md#paying-the-directions)
$v_e=D_e-1\pm T_iH$ with $D_e$ the number of selected changes,
and $\sum_i S_i=N-3$. Each sign contributes $32I(f)$ to
$\sum_e D_e$. Consequently
$$
   \sum_e(v_e-S_{i(e)})=4(C-24),\qquad
   \sum_e |v_e-S_{i(e)}|\le 4(34-C)                              \tag{3}
$$
if $\sum_e(v_e-S_{i(e)})_+/2\le10$. In each direction the sum
of the upper sixteen caps minus the sum of the lower sixteen
is the minimum absolute deviation from a common value. The six
spreads must therefore sum to at most the right side of (3).

The program uses this when the product of group sizes before
restoring actual signs reaches 256. Within a group, on the
sixteen antipodal edge pairs of one direction the change vector
is always the first one or its bitwise complement. The program
checks this directly. It also follows since the signs differ by
a linear function, so their half-differences on all parallel
edges differ by the same integer, and we may reduce modulo two.
For each direction tabulate the minimum spread over binary choices
still available, ignoring their compatibility with other directions
and any ordering restrictions. A binary tree indexes prefixes
of the variable choices. Sum the six minima to get a lower bound
for the whole prefix. After this test restore actual signs in
nondecreasing order in repeated groups. The independent check
by direct counting and dynamic programming still runs on one
choice per exact sum **before** pruning.

### Restoring every tie

An actual ten-loss allocation must be optimal even in the
relaxation allowing arbitrary signed direction payments, by the
nine-loss exclusion in the same calculation. No payment can
exceed its largest cap. Otherwise decrease it by two and
increase a payment with positive loss by two. The first change
is free and the second strictly improves the loss, a contradiction.

Whenever the greedy test costs ten, [the final search](ten_equality.hpp)
therefore enumerates every nonnegative reduction $r_i$ from the
maximum $v_i^*$, in steps of two. The required total reduction
is $(3-N+\sum_i v_i^*)/2$ and each unit costs at least one.
An entry loses exactly
$$
                      (r_i-(v_i^*-v_e)/2)_+ .
$$
These lower bounds exhaust the ten actual losses. The two
opposite caps can be assigned to their edges using either
global convention for the sign of $T_iH$, since switching the
convention complements every transversal.

The assertions check multiplicity one, a single omitted pair
and the distance counts. Finally try all 32 choices of origin on
the other pairs and require that one give all ten distances two.
This proves the layer assertion. The counts below concern
the relaxed calculation, without claiming that every collection
comes from a full coloring.

~~~sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra -DMATCHING_EQUALITY \
    ten_losses.cpp -o /tmp/ten-equality
leancap-run /tmp/ten-equality
~~~

| Stage | Count |
|---|---:|
| Favorable initial signs | 6,369 |
| Pairs tested and passed | 110,205,004 and 27,922,500 |
| Residual sign orbits | 4,221 |
| Targets with zero, one and two increments | 4,221, 724 and 126 |
| Targets with more increments | 0 |
| Columns before and after the norm test | 74,170,344 and 50,912,659 |
| Search nodes | 747,216,503 |
| Exact sums, of which tested for spread | 465,113 and 92,601 |
| Prefixes discarded by spread | 471,200 |
| Allocations tested after restoration | 20,983,023 |
| Collections attaining ten, and optimal reductions | 282 and 282 |
