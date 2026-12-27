# All twelve projections can cost more

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The example

In a partial proper three-coloring of five-sets on twelve
points there can be **93 pairwise intersecting misses**,
all active, with **at least 99 rainbow four-sets in every
one-point projection**. Here we use the
[projection off a point](Projecting-Misses.md#a-coloring-after-deleting-any-point),
which is uniquely determined in this example. So the minimum
length of the twelve projected lists need not be a lower
bound for the number of misses.

Use three triples $P,B,C$, a pair $D$, and a point $e$.
On four-sets $S$ of the nine points outside $P$, put
$b=|B\cap S|$, $c=|C\cap S|$, $d=|D\cap S|$. Use these
labels in order.

* Red if $b=3$ or $e\in S$ and $b\ge1$.
* Blue if $b=0$ and either $c<3$ or $d>0$.
* Blue if $e\notin S$ and either $b=1,d>0$ or $b=d=2$.
* Otherwise leave the site missed.

For five-sets use green on sites with at least two points
of $P$, and use the four-set label on those with exactly
one. Away from $P$ use the opposite of the complementary
four-set label, choosing red when that complement was
missed. The misses have exactly one point of $P$ and their
other four points have the following possibilities.

| Pattern | Choices off $P$ |
|---|---:|
| $C+e$ | 1 |
| $C$ and one of $B$ | 3 |
| Two of $B$, one of $C$, one of $D$ | 18 |
| Two of $B$ and two of $C$ | 9 |

These four-set patterns are pairwise intersecting. The
[triple projection theorem](Projecting-Triples.md#ninety-losses-at-twelve-points)
already gives 90 in this case.

## Counts and weighted contributions

For a projection off $y$, count a projected rainbow four-set
$A$ with $A+y$ originally missed at unit weight. Call all
others gains. Here is a weighting of the gains that can assign
**less than 90 in one projection**, even including the unit
weights. Each miss $S$ avoiding $y$ has the unique exterior
colors $c_S(t)$ of the colored sites in $S+t$. Let $J,K$
be its two parts other than the one containing $y$. For
each $u\in J,v\in K$ send $1/(|J||K|)$ to
$$
                          U\setminus(S\cup\{y,u,v\}).
$$
The recipient is originally rainbow but need not remain
rainbow after projection. Count the charge only if it is a
gain.

| Location of $y$ | Unit weights | Gains | Total rainbow | Weight on gains |
|---|---:|---:|---:|---:|
| $P$ | 31 | 92 | 123 | 62 |
| $B$ | 57 | 42 | 99 | 36 |
| $C$ | 48 | 60 | 108 | 45 |
| $D$ | 27 | 81 | 108 | 66 |
| $e$ | 3 | 99 | 102 | $153/2$ |

In the last row nine distinct recipients drop out, losing
$27/2$ in weight. Even if all recipients are counted, the
number of distinct gains can be larger than the number
of ordinary misses paying them, as in the first four rows.

## Check

Here is a direct Python check, with zero for green, one for
red, two for blue and three for missed.

~~~python
from fractions import Fraction
from itertools import combinations, product

U = set(range(12))
P, B, C, D = map(set, (range(3), range(3,6), range(6,9), range(9,11)))
e = 11

def layer(W, r):
    return [frozenset(s) for s in combinations(W, r)]

def four(S):
    b, c, d = len(S & B), len(S & C), len(S & D)
    if b == 3 or (e in S and b):
        return 1
    if not b and (c < 3 or d):
        return 2
    if e not in S and ((b == 1 and d) or b == d == 2):
        return 2
    return 3

def color(S):
    if len(P & S) >= 2:
        return 0
    if P & S:
        return four(S - P)
    return 2 if four(U - P - S) == 1 else 1

f = {S: color(S) for S in layer(U, 5)}
assert all(f[S] != f[T] for S in f for T in layer(U-S, 5))
M = [S for S in f if f[S] == 3]
assert len(M) == 93
parts = {}
for S in M:
    a = {}
    for t in U-S:
        a[t], = {f[T] for T in layer(S | {t}, 5)} - {3}
    assert len(set(a.values())) == 3
    parts[S] = a

for y in (0, 3, 6, 9, 11):
    W = U - {y}
    g = {S: f[S] if f[S] != 3 else parts[S][y] for S in layer(W, 5)}
    assert all(g[S] != g[T] for S in g for T in layer(W-S, 5))
    R = {A for A in layer(W, 4) if len({g[A | {x}] for x in W-A}) == 3}
    gains = {A for A in R if f[A | {y}] != 3}
    recipients = set()
    weight = 0
    for S in M:
        if y in S:
            continue
        a = parts[S]
        J, K = [[t for t in a if a[t] == i] for i in range(3) if i != a[y]]
        for u, v in product(J, K):
            A = frozenset(W-S-{u,v})
            recipients.add(A)
            if A in gains:
                weight += Fraction(1, len(J)*len(K))
    assert gains <= recipients
    print(len(R-gains), len(gains), len(R), weight, len(recipients-gains))
~~~
