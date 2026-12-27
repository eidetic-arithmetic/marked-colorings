# Twelve exact classes for matching covers

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

## The signed optima

On twelve points let $Z_A(h)$ minimize the total **signed
integer** weight on five-sets subject to retaining weight at
least $h$ on every perfect matching. A matching retains a site
if it contains no matched pair. Let $N(h)$ require nonnegative
integer weights. For every integer $t$,
$$
                     Z_A(r+16t)=z_r+66t
$$
on the following twelve classes. The last row gives sufficient
$t$ for the same formula for $N$. The thresholds in that row
are upper bounds on the onset.

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 10 | 12 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $z_r$ | 0 | 6 | 10 | 16 | 18 | 24 | 28 | 34 | 40 | 44 | 52 | 65 |
| Sufficient $t$ | 0 | 48 | 36 | 72 | 144 | 132 | 180 | 2 | 50 | 38 | 0 | 0 |

The [uniform lower bounds](Witt-Period.md#the-result) apply to
signed weights by [translation in both directions](Witt-Period.md#why-the-bounds-repeat-from-the-first-term).
The Witt design changes demand by exactly sixteen and cost by
66. The rows at zero, [twelve](Cycle-Cover.md#the-exact-progression)
and [fifteen](Witt-Period.md#fifteen-is-exact) already have
nonnegative witnesses. We construct witnesses at one, two
and four, and combine them with [eight](Small-Covers.md#an-explicit-signed-optimum).

## Four profiles

Write $I_U(M)$ for the indicator that the matching $M$ pairs
a given four-set $U$ internally. For $h=1,2,4,8$ use
$$
                   R_h(M)=h\left(1+\sum_{U\in D_h}I_U(M)\right).
$$
Take the following families.

* $D_1$ contains all fifteen unions of two edges of the fixed
  matching $(0,1),(2,3),\ldots,(10,11)$.
* Label points $0,\ldots,6$ with the nonzero three-bit vectors
  $1,\ldots,7$. Take as $D_2$ the seven sets cut out by
  $a\cdot x=1$ over $\mathbb F_2$, one per nonzero $a$.
* $D_4$ is the partition into consecutive blocks of four.
* $D_8$ consists just of the first block.

In each case $|D_h|=16/h-1$. A prescribed four-set is internal
on $3\cdot105$ of the 10,395 matchings, a proportion $1/33$.
Since a site is retained with probability $8/33$, the required
total is $(33h+h|D_h|)/8=4h+2$. The key issue is realizing
each profile integrally.

The [coefficient lists](signed_profiles.py) specify the
weights for $h=1,2,4$ by orbits. A permutation is given by the
images of $0,\ldots,11$ in that order. Sort the orbits by
their least mask, with point $i$ having bit $2^i$. Give
**each site** in the orbit the displayed weight. The lists
were found by solving integer linear equations for the
conditional counts on one and two prescribed edges after
identifying sites in the same orbit.

Here is a finite verification independent of the search. Generate
all matchings by joining the least unused point to each possible
partner in turn. For each matching take one end of each of the
six edges and delete one of the six chosen points. Discard
duplicates. These are exactly the 192 retained sites, since a
retained site omits precisely one edge. Sum their coefficients
and compare pointwise with $R_h$ using the fifteen unions
of two matched pairs. Running
`leancap-run python3 -B signed_profiles.py` verifies the
identities and gives the following counts.

| $h$ | Signed total | Retention and number of matchings |
|---:|---:|---|
| 1 | 6 | 1 on 6,784, 2 on 3,120, 4 on 460, 8 on 30, 16 on 1 |
| 2 | 10 | 2 on 8,400, 4 on 1,890, 8 on 105 |
| 4 | 18 | 4 on 9,504, 8 on 864, 16 on 27 |
| 8 | 34 | 8 on 10,080, 16 on 315 |

Add the witnesses for $1+2,1+4,2+4,1+8,2+8$ to attain the
five remaining totals in the table. At six this uses the
[small even excess bound](Low-Excess.md#results). Their excesses are
pointwise nonnegative, so there is no compatibility condition
on the choices of labels.

## Returning to multisets

Adding one copy of all 792 sites increases retention by 192
and total by $12\cdot66$. Thus a minimum coefficient $-c$
suffices for ordinary equality from $t=12c$ on. In the
displayed labeling the negative minima at $1,2,3,4,5$ have
magnitudes $4,3,6,12,11$. At six add the constructions for two and
four. For eight use the
[cyclic multiset](Small-Covers.md#a-nonnegative-realization)
at $t=2$, adding the ordinary witnesses at one and two to
obtain the thresholds for nine and ten.

## Remaining signed questions

For $r=7,11,13,14$ the current lower and upper bounds for
$Z_A(r)$ are respectively $32$–$33$, $49$–$50$,
$57$–$58$ and [$61$–$62$](Low-Excess.md#results). The upper bounds come from
$8+15-16$, $1+2+8$, $12+1$ and $12+2$.
Subtracting sixteen here means subtracting one Witt design.
The residual question is which nonnegative matching excesses
of the required means admit an integral lift to site weights.
