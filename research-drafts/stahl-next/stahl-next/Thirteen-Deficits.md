# At least 58 marked deficits on twelve points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

Give the twelve points arbitrary nonnegative integer weights
of total $w$. Take $w+3$ intersecting families of five-sets.
Count a deficit at a five-set $Y$ by $(1+e(Y)-b(Y))_+$, where $e(Y)$ is its weight and
$b(Y)$ its number of memberships. The sum of deficits, with multiplicity, is
**at least 58**.

Indeed [57 is already necessary](Fifty-Seven.md#the-bound).
At 57 take [the matching with thirteen retained deficits and
at most nine omitting each pair](Twelve-At-57.md#the-theorem).
The [spare-budget check](#excluding-spare-sign-budget) forces
equality in the cube budget. At equality we may
[split each disconnected disagreement](#splitting-a-sign-while-preserving-all-site-bounds)
without worsening the loss on any site, and
[the equality check](#the-equality-enumeration) leaves no list
with the required signed price. This excludes 57.

## Necessary conditions

Use the [marked problem on twelve points](Fifty-Seven.md#the-bound).
At total 57 every matching retains at least thirteen occurrences.
Fix [a matching retaining thirteen with maximum omission at most nine](Twelve-At-57.md#the-theorem).
We use this bound on the chosen matching only. Its list $F$
has [signed price](Simultaneous-Pairings.md#the-signed-counts)
$P=3W+S\le 24\cdot57-99\cdot13=81$.

As in [the six-cube reduction](ten-losses.md#paying-the-directions),
write $H$ for the odd, odd-integer-valued residual. Keep the $N$
odd signs of positive cost, of total cost $C$. Their sum differs
from $H$ by a linear function. On each antipodal pair of edges
in direction $i$, write $D_e$ for the number of changes,
$t_e=|T_i H(e)|$, and put $U_i=1+S_i$ in the payment notation.
Thus $\sum U_i=N+3$. The two losses $a_e,b_e$, with the larger
cap first, satisfy
$$
 r_e=(D_e-U_i+t_e)/2\in\mathbb Z,\qquad
 a_e\ge(r_e)_+,\qquad b_e\ge(r_e-t_e)_+ .
$$
As in [the twelve-deficit identity](Twelve-Deficits.md#splitting-at-equality-in-the-sign-budget),
$$
 \sum_e r_e=C+j(H)-24,\qquad
 \sum_e(a_e+b_e-r_e)=37-C-j(H).                              \tag{1}
$$
Each term in the last sum is nonnegative.

## Excluding spare sign budget

On this matching one necessarily has **$C+j(H)=37$**. The
assertion holds for every choice of odd extensions of the colors
and even for the relaxed sign and payment data above. In fact
the exclusion through 36 needs only a list of thirteen, maximum
omission nine, and $P\le81$.

To see this, test $C+j(H)\le36$ using
[the sign search with $R=12$](Twelve-Deficits.md#enumerating-exact-totals).
The number 12 here controls the sign budget, while the site
allowance is thirteen. No positive signs would make $H$ linear,
contrary to $j(H)\le36$. For each target $H$ the test considers
**all** total costs from 2 through $36-j(H)$ having nonnegative
required gap. If only one direction has a nonzero average,
at least four losses are outside that direction. On every such
pair $a_e,b_e\ge r_e$ implies $a_e+b_e-r_e\ge(a_e+b_e)/2$.
By (1) the sign budget then drops to 35.

At each exact sum restore all sign choices subject to
[the spread bound](Matching-46.md#pruning-by-the-spread-in-each-direction)
$4(37-C)$. Enumerate [reductions from the six maximum caps](Eleven-Deficits.md#why-the-relaxation-preserves-a-whole-layer)
at total loss at most thirteen, with at most nine units per
direction. As there, the checker verifies positive total
reduction and the reduction gives a sublist of the original
losses site by site. For any such sublist $F'$ of size $m'$,
the [partial-list inequality](Simultaneous-Pairings.md#the-signed-counts)
requires
$$
            P(F')\le 81+45(13-m').
$$
Equivalently each missing site can change ten pair products
and one entry in each of the fifteen partitions. The checker
finds no reduction passing this test. The splitting lemma and
path test are unnecessary for this exclusion.

### Slack replay

Run [the checker](twelve_deficits.cpp) with assertions enabled.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DTHIRTEEN_SLACK twelve_deficits.cpp -o /tmp/thirteen-slack
leancap-run /tmp/thirteen-slack
~~~

There are 33,888 sign orbits, with at most three magnitude
increments on any surviving target. Thus each $t_e\le7$,
and the packed change counts have at most fourteen summands.
The shifted caps in the payment test lie in $[24,52]$,
with each initial maximum at least 31. At most thirteen
steps of size two are made on a direction before rejection.

| Stage | Count |
|---|---:|
| One, two, three increments | 10,228, 2,237, 5 |
| Columns before and after the norm test | 873,395,567 and 736,357,219 |
| Search nodes | 23,470,556,279 |
| Exact sums | 46,376,639 |
| Allocations | 2,022,539,271 |
| Reductions with total through thirteen and each count through nine | 3,573 |
| Reductions passing the price bound | 0 |

The first run used a progress counter and wrote every list
passing the price bound to a separate file. That file was
empty. The mode in `54054619b` also asserts the zero count
directly. The standalone replay using the source at `9f9aa451a`
reproduced all seven counts.

## Splitting a sign while preserving all site bounds

Consider **any fixed** $H$ and list of allowed losses admitting
these sign and payment data. Among all such data minimize $C$,
then minimize the sum of the squares of the individual positive
costs. The payments can be arbitrary integers subject to the
displayed sum, parity and bounds. This is the relaxation used in
the sign search. In particular, there is no constraint on the
number of free coordinate signs.

For every remaining sign $f$ and signed coordinate $u=\pm x_i$,
the set
$$
 X=\{x:u(x)=1,\ f(x)=-1\}
$$
is connected in that five-dimensional face whenever $|X|\le16$.
The same proof works in a $d$-cube with cutoff $2^{d-2}$, using
cost proportional to influence minus one.

Indeed, suppose the components are $X_1,\ldots,X_m$, $m>1$.
Take $f_j$ equal to $u$ flipped on $X_j$ and on its antipodal
image in the opposite face. This makes $f_j$ odd for **any**
subset $X_j$ of the positive face. Then
$\sum f_j=f+(m-1)u$. Increase $U_i$ by $m-1$. On every edge
outside direction $i$ the number of changes is unaltered,
since adjacent members of $X$ lie in the same component.
On an $i$-edge compare its endpoint in the positive face and
the antipode of its other endpoint, also in the positive face.
If both belong to $X$ and lie in different components,
$D_e-U_i$ decreases by two. In all other cases it stays fixed.
Thus no site requires more losses, and the cap parities persist.

The cost is proportional to the total number of changes in
excess of the number for one coordinate per sign. Consequently
the replacement never raises total cost. Every new sign has
positive cost, since it differs from $u$ on strictly between
zero and sixteen positive-face vertices, whereas another signed
coordinate differs on zero, sixteen or thirty-two. In case of
equal total cost the sum of squares strictly decreases. This
proves the claim. If both signs of a coordinate give sets of
size sixteen, the test applies to both.

## A path test at equality

When $C+j(H)=37$, (1) gives $a_e=r_e\le t_e$ and $b_e=0$.
Every direction has a pair with $r_e=0$, whence
$$
 U_i=\min_{e\parallel i}(D_e+t_e)\ge\max_{e\parallel i}(D_e-t_e).
$$
For any path $B$ from a vertex to its antipode using each
direction once, let $z_B(f)$ be half the number of changes of
$f$ beyond the first on this path. It is a nonnegative integer
by oddness. Sum the defining equations for $r_e$ to obtain
$$
 \sum_f z_B(f)=\frac{3-\sum_{e\in B}t_e}{2}+\sum_{e\in B}r_e.       \tag{2}
$$
Thus any subcollection of the signs gives a lower bound for the
loss on every such path. In particular if $\sum_{e\in B}t_e=1$,
two units of excess already force the unique positive-capacity
pair on the path to carry a loss. Three units are impossible.
The same loss can be forced by many paths and should be counted
only once.

## The equality enumeration

We show that a list as above cannot have $C+j(H)=37$ either.
By the splitting lemma we need only signs with connected
disagreements on every indicated face. If a split reduces cost,
the resulting data have already been excluded by the slack
test, with the **same** $H$ and the **same** allowed losses.
Consequently the reduction to connected disagreements is
legitimate even though the number of positive-cost signs may
increase.

### Choosing the sign and the magnitudes

Use [the nonlinear operator and energy identity](ten-losses.md#choosing-the-residual-sign)
at $R=13$, $B=37$. On odd functions
$$
 Q=\tfrac{13}{8}P_3+\tfrac{29}{8}P_5,\qquad q_F=256QF.
$$
Dots here are sums over 32 antipodal representatives. For
$h=\operatorname{sgn} H$, put $c_0=37-j(h)=c(h)-3$.
We need $c_0\ge2$. Compute
$$
 z=\max\left(\{0\}\cup\left\{
 \left\lceil\frac{q_h\cdot f-1024c(f)}{c(f)}\right\rceil:
                    2\le c(f)\le c_0\right\}\right),\qquad A=1024+z.
$$
This time the checker starts with **all** orbits of $h$.
Use the 37 least even halves under the parity-preserving group
and every odd half. To obtain the [key](loss_orbits.hpp), choose
which source half goes first, minimize it, then minimize the
other half under the stabilizer. Take the smaller packed word
from the two source choices. This is constant on orbits and
the output itself has one of the 37 allowed first halves.
Keep the inputs equal to their key. Before that last test
the same loop computes the maximum $N(c)$ of $\|q_f\|_1$
at each individual cost, where the norm sums absolute values
over the 32 representatives.

To compute $z$, fix the even half of $f$, with
$a=\sum_{\rm even}xf(x)$. The maximum of $q_h\cdot f-1024c(f)$
over the odd half is
$$
 -16384+\sum_{\rm even}q_h(x)f(x)
             +\sum_{\rm odd}|q_h(y)+64a\cdot y|.
$$
Take the maximizing signs and try each subset of flips,
paying twice the absolute coefficient, as long as the value
stays nonnegative. This includes ties. Inspect the actual
cost at every subset. Negative values cannot improve zero.

For every sign used the gap $g(f)=Ac(f)-q_h\cdot f$ is
nonnegative. The total gap at equality must be
$$
 G(H)=A(37-j(H))-q_h\cdot H.
$$
With $u_x=32(37+3h(x)P_1h(x))$ and $t_x=(|H(x)|-1)/2$,
the same energy identity gives
$$
 G(H)\le G(h)-2\sum_x u_xt_x.
$$
Here $u_x>0$, the boundary term subtracted in the identity
is nonnegative and $z(j(H)-j(h))\ge0$. Thus retain precisely
the keys with $c_0\ge2$ and $G(h)\ge0$, and try all magnitude
increments subject to $2\sum_xu_xt_x\le G(h)$. Continue through
failed intermediate targets. For each target require
$G(H)\ge0$ and $37-j(H)\ge2$. A single active direction
would have to bear all thirteen losses. Under the stabilizer of
$h$ keep the lexicographically greatest vector of absolute
values, then use only symmetries fixing $H$.

At $G(H)\ge5600$ first try just the capacities $0\le r_e\le t_e$.
Choose thirteen units, allowing repeats up to the capacities
and at most nine per direction. The price uses only even
products so the orientation within each opposite pair is
irrelevant. A price through 81 or attempting to inspect more
than 500,000 complete lists sends the target on to the sign
search. Only exhaustion without such a list discards the target.

### Leaving the largest gap to the end

For a fixed target write $G=G(H)$ and $C=37-j(H)$. We need
$$
              \sum_f (c(f),g(f),q_f)=(C,G,q_H).               \tag{3}
$$
Sort the signs by increasing gap, then decreasing cost, then
the [linear index modulo $2^{64}$](ten-losses.md#matching-the-nonlinear-part).
In a sum of at least two signs, every sign except possibly
the last has $c\le C-2$ and $2g\le G$. Generate just this
table by the affine odd-half calculation with $A$ in place
of 1024 and reversed objective. Discard disconnected
disagreements, using bipartite reachability between the two
parities with direction $i$ deleted. Also discard a sign if
$\|q_H-q_f\|_1$ exceeds the largest sum of $N(c')$ under the
remaining cost budget. For fixed cost, gap and index, check
that the nonlinear vectors agree and keep every variant.

To find a last sign outside the table, let $R_0$ be $H$ minus
the preceding signs. We require $R_0-f$ linear. The six
coordinates restricted to the sixteen even representatives
are mutually orthogonal of squared length sixteen. Projecting
off them, the even half of $f$ therefore has a prescribed image.
More precisely, if $w$ is the weight vector for the full index
and $X$ the even coordinate matrix, use the weights
$(16I-XX^T)w_{\rm even}$ on that half. All 65,536 even words
are indexed by this scalar. For each hit, subtract the even
contribution from the required **full** index and look up every
odd word with the remaining contribution. Check cost,
connectivity and the full 32-entry vector in (3) exactly.
All index collisions can do is supply additional candidates.
Both indices are unchanged by the choice of preceding variants.

The empty prefix always tests a one-sign finish this way. After
a nonempty prefix a last sign with twice its gap at most $G$
must already occur in the table. Use the full index there
instead, checking the vector and order. This accounts for a
tie at half the gap.

### Bounds used during the search

A block consists of all groups of one cost and gap. Walk the
blocks and groups in order with repetition. The
[stabilizer comparison](ten-losses.md#matching-the-nonlinear-part)
can reject an index if a symmetry fixing $H$ and previous
groups sends it to a smaller one. Indeed the transformed signs
pass the same tests, including connectivity in all coordinate
faces. Resorting would improve the least sorted solution.
The checker can also omit this comparison at any step.

For each suffix of blocks and remaining cost, bound the
minimum gap from below and the maximum sum of norms from
above. Beyond the last block allow one unlisted term with
gap at least $\lfloor G/2\rfloor+1$ and norm at most $N(c)$.
On adjoining a block, either omit it or use one term and
repeat with less cost, allowing termination at exact cost.
Use the largest norm in the block. The lower bound on gap
is applied after a nonempty prefix, since the initial
one-term case can have full cost at gap zero.

When at least two terms remain and the next gap is $g$,
require $2g$ at most the remaining gap. After choosing its
block, if cost $r$ and gap $s$ remain there are at most
$\lfloor r/2\rfloor$ terms, also at most $\lfloor s/g\rfloor$
when $g>0$. Use the upper bound from $N$ again with that
number of terms and exact cost $r$. If only one term can
follow and $2s\le G$, the two blocks are known. Iterate
the shorter range and look up the complementary index in
the other, checking the full sum and respecting the order.

### A lower bound for one sign in every dimension

Here is also a direct check on the one-term case in (3).
On a $d$-cube, $d\ge2$, let $T=\sum_iT_i$ and
$B=(d-1)I-T$. On odd functions $B$ is positive semidefinite,
with eigenvalue $k-1$ at odd level $k$. Its kernel consists
of linear functions. If $H$ is odd and $|H|\ge1$, then
$$
 \langle H,BH\rangle+\sum_i\|T_iH\|_1
       \ge d-1+(d-2)\mathbb E(|H|-1).                          \tag{4}
$$
In fact write $h=\operatorname{sgn} H$ and bound the second
term below by $\langle h,TH\rangle$. Expand the quadratic at
$h$ and discard $\langle H-h,B(H-h)\rangle$. The constant is
$d-1$. The linear term is
$\langle (d-1)h+Bh,H-h\rangle$, and $hBh\ge-1$ pointwise
because $hT_i h\le1$. This gives (4).

On the six-cube, if $H-f$ is linear for a single sign $f$,
then $8\langle H,BH\rangle=c(f)$ and (4) gives
$c(f)+j(H)\ge40$. Thus even a one-term finish at the root
with zero gap cannot occur. The checker tests it directly
as well.

### Restoring the changes in the six directions

For two variants $f,f'$ the difference is linear. Their
half-differences on edges in a fixed direction differ by
a constant when the edges are oriented by that coordinate.
Each half-difference belongs to $\{-1,0,1\}$. Thus the two
change masks are identical or complementary throughout that
direction, also checked directly when the group is used.

For each direction separately, add the fixed masks and
branch over the two choices at every variable mask. Determine
$U_i$ from the minimum of $D_e+t_e$. In particular on any
pair with $t_e=0$ the change count must equal $U_i$.
Keep a branch precisely when the resulting $r_e$ in that
direction are integers in $[0,t_e]$ and sum to at most nine.
Mark every prefix with some successful continuation.

Now restore the **actual six choices together** for each
sign variant. Discard a prefix if any of its six individual
prefixes lacks a continuation. For repeated groups it is
enough to take variants in nondescending order. At a complete
restoration check $\sum U_i=N+3$, form the thirteen losses,
and check their signed price. It suffices to take either
orientation at each pair. The cost budget is at most 29, so
there are at most fourteen signs. The sixteen four-bit change
counts per direction have no carries.

### Equality replay

From this directory run [the integer checker](thirteen_equal.cpp)
with assertions enabled.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra thirteen_equal.cpp -o /tmp/thirteen-equal
leancap-run /tmp/thirteen-equal
~~~

| Stage | Count |
|---|---:|
| Residual signs with $c_0\ge2$ up to symmetry | 109,941 |
| Even halves with nonnegative maximum, signs checked | 4,388,103 and 8,277,899 |
| Retained sign orbits | 68,030 |
| Targets at zero, one, two, three increments | 68,030, 40,870, 6,076, 201 |
| Preliminary support tests, closed by exhaustion | 905 and 3 |
| Complete lists visited in those tests | 401,940,440 |
| Targets entering the sign search | 98,812 |
| Prefix columns before and after the filters | 30,627,756 and 16,529,927 |
| Search nodes | 334,307,856 |
| Exact sums | 25,272,078 |
| Sums rejected by an individual direction | 21,788,706 |
| Allocations reaching the final payment test | 1,442 |
| Lists with price at most 81 | 0 |

These are counts in the enumeration, with no requirement of
inequivalence between the lists counted. The first pass on
`ea07e7f4d` used a precomputed table of sign keys and reported
any unfinished target separately. There were none. Inequality
(4) covers the one-term case at zero gap in that pass. The standalone checker
also computes the keys and tests that case directly. Its replay
at `9f9aa451a` reproduced the full table.

## The next retention cutoff

[Even 59 sites](Witt-Period.md#six-and-fourteen) admit a matching
retaining **at most thirteen**. A matching retaining at most
eleven [forces at least 60](Layer-Prices.md#the-result). Thus
at totals 58 and 59 only minima twelve and thirteen remain. At minimum
thirteen the signed price allowance at total 58 is
$24\cdot58-99\cdot13=105$. By [switching the most frequent
omission](Thirteen-Switches.md#two-bounds-for-arbitrary-multisets)
one may still use the nine-omission cutoff at this price.
