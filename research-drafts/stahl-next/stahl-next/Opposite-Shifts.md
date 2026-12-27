# Two colors on eleven, twelve and thirteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Two intersecting families of five-sets have the following sharp
bounds. A site in both families counts just once in the union.

| Points | Largest union | Fewest uncovered sites |
|---:|---:|---:|
| 11 | 362 | 100 |
| 12 | 540 | 252 |
| 13 | 825 | 462 |

At eleven use two disjoint blocks of five points and take all
sites meeting a given block at least three times for each color.
Each family has $10\binom62+5\binom61+1=181$ sites, and no
site belongs to both. At twelve and thirteen use two full stars.
These constructions prove sharpness.

Here is a useful strengthening at eleven. Let $F,G$ be the
families and put $L=420-|F|-|G|$, the combined shortfall from
the Erdős–Ko–Rado bounds. For $0\le L\le57$ we have
$$
  |F\cup G|+\left\lfloor\frac{2(57-\max(20,L))}{3}\right\rfloor
  \le362.                                                    \tag{1}
$$
For $L\le29$ we also have $|F\cup G|\le341$.
These statements charge extra for retaining large classes.
They let one account for the exceptional members of other
classes when replacing them by stars.

## Opposite shifts

Take any rank $k$ and order $n\ge2k$. For $x<y$ shift $F$ toward
$x$ and $G$ toward $y$ simultaneously. In each transposed pair
of sites interchanged by swapping $x,y$, a family occupying just
one site takes the one containing its preferred point. Leave
all other memberships unchanged.

Each family keeps its size and remains intersecting. Indeed a
newly disjoint pair in $F$ must include one newly shifted site
through $x$ and one retained site through $y$ avoiding $x$.
The latter was retained only because its mate was already
present. That mate and the original unshifted site were disjoint.
The other direction is symmetric. The size of the union cannot
decrease on any transposed pair, since the two preferences are
opposite. Repeat whenever either family changes. The sum of
the entries in members of $F$ minus the corresponding sum for
$G$ strictly decreases, so this terminates.

Each family is now an order ideal in its own ground order
(the second order is reversed), comparing sorted $k$-sets
coordinatewise. Indeed a decrease can be performed one point
at a time, starting at the smallest coordinate.

## A single finite list for every order

On the first $2k$ points in this order, an intersecting ideal
cannot contain both members of any complementary pair. Complete
it to an ideal containing exactly one of each pair. To see this,
the included sites form a down-set and their complements an
up-set, since complementation on $[2k]$ reverses the order.
Among still undecided sites, include a minimal one and exclude
its complement. These decisions preserve both closure conditions.
Continue until none remain.

Let $I$ be the resulting ideal. With coordinates starting at
one, define
$$
      \pi(A)_i=\min(a_i,k+i),\qquad a_1<\cdots<a_k .
$$
This gives the largest site of $[2k]$ below $A$. The lift
$\{A:\pi(A)\in I\}$ contains the original family. It is
intersecting. In fact $[2k]\setminus\pi(A)$ consists of the
first $k$ points outside $A$. This follows by scanning in
order until the $k$th such point, then filling the remaining
positions of $[2k]$ into $\pi(A)$. If $B$ misses $A$, those
first $k$ points are below $B$ and hence below $\pi(B)$.
Having both projections in $I$ would put a complementary
pair in $I$.

It therefore suffices to check lifts of two completed ideals,
one in each ground order. Completion can only increase the
union and decrease $L$, so any of the asserted bounds for
the completed pair implies its version for the original pair.

## Finite check

Run `leancap-run python3 -B opposite_shifts.py` with assertions
enabled. [The checker](opposite_shifts.py) indexes the ten-point
sites in lexicographic order. Complementation reverses this list.
Forbid each site above its own complement, forcing that complement
in. For a still undecided complementary pair, branch on which
site is included. Force everything below the chosen site in
and everything above its complement out. The two forced sets
are disjoint by the initial exclusion. Neither set can conflict
with earlier decisions, since a previous exclusion below the
choice or inclusion above its complement would have decided
the pair already. The recursion produces 37,145 distinct ideals.

For each ideal form both lifts as bit sets on the original sites.
The second uses the reversal of **point labels** before projection.
Order the ideals by decreasing lifted size. Swapping two ideals
does not change the union size, by reversing the ground. Skip
pairs whose size sum is less than the displayed construction,
since even their disjoint union could not improve it. At eleven
all pairs in (1) have size sum at least 363, so these are checked
too.

| Order | Pairs tested including repetitions | Pairs attaining the maximum |
|---:|---:|---:|
| 11 | 2,202,305 | 6 |
| 12 | 49,714 | 1 |
| 13 | 1,044 | 1 |

For example the largest union at eleven among lifted pairs of
charge at most $L$ changes at the following values. These are
also sharp for general families by the reduction above.

| $L$ | 0 | 13 | 18 | 23 | 26 | 28 | 30 | 33 | 35 | 37 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Union | 336 | 337 | 338 | 339 | 340 | 341 | 342 | 343 | 344 | 345 |

| $L$ | 38 | 41 | 43 | 46 | 48 | 51 | 53 | 56 | 58 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Union | 346 | 347 | 349 | 350 | 353 | 354 | 357 | 358 | 362 |

At twelve the checker also scans all pairs with size sum at
least 532. Among pairs with neither lifted size equal to 330
the largest union is **532**. By the equality case of
Erdős–Ko–Rado, size 330 means a full star. Thus any pair
with union above 532 has at least one family contained in a
star after shifting. This last conclusion concerns the shifted
families before completion.

The counts of maximizing pairs refer only to these ordered
lifts up to interchange. A classification before shifting
would require control of the equality steps.
