# The price of a full grid at two disjoint transversal pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let three intersecting families of five-sets on twelve unmarked
points be green, red and blue. Green meets a pair $I$ in every
member, red meets a disjoint pair $J$ in every member. Keep
one color at each covered site. Write $V$ for the other eight
points. For $Q\in\binom V3$ consider the five sites
$$
                Q+i+j\quad(i\in I,\ j\in J),\qquad V\setminus Q .
$$
Call the first four the grid. Count a triple $Q$ in $m$ just if

* the five sites are covered, and all four grid labels agree,
* some four-set $P\subset V\setminus Q$ has at least two
  nonblue labels on its four extensions into $I\cup J$.

The minimum number of misses is at least **$95-m$**, already
on the 560 sites consisting of the five-site blocks and the
single-point extensions of ordinary four-sets. In particular any
strict improvement on 90 needs at least **six** such monochromatic
grids in every choice of retained labels. Each must be entirely
green or entirely red, since the complementary site can only be
blue. Nothing is assumed about the common intersection of the
double traces. For [overlapping transversal pairs](Shared-Pair.md#a-sharp-105-on-twelve-points)
the sharp bound is 105 without the grid count.

## Two projections to nine points

Write $u(P),b(P)$ for the numbers of nonblue and blue labels
on the four extensions of $P$. Use the families
$$
 A=\{u\ge2\},\quad E=\{u\ge3\},\quad D=\{u=4\},\qquad
 B_j=\{b\ge j\}.
$$
For any family $X$ of four-sets write $S(X)$ for the triples
disjoint from some member. This is the shadow of its complements.
Use two tests $(X,Y)$, namely $(E,B_2)$ and $(D,B_1)$, and put
$$
               K(X,Y)=S(X)\cap S(Y).
$$

On each of the 35 splits $\sigma$ of $V$ into complementary
four-sets take the maximum number of sides one can label, using
a first label only in $X$ and a second only in $Y$, each at most
once on the split. Write $s_\sigma,t_\sigma$ for these scores
in the two tests. Put $K_1=K(E,B_2),K_2=K(D,B_1)$. Then
$$
             |K_1|\ge\sum s_\sigma-40,\qquad
             |K_2|\ge\sum t_\sigma-40 .
$$
Indeed, add a ninth point $z$ and give $z+Q$ any label unused on
four-sets disjoint from $Q$. This is possible off $K(X,Y)$ and
all new sites meet. Each test therefore covers at least its
score plus $56-|K(X,Y)|$ sites by two intersecting families.
Use the [nine-point bound of 96](marked-nine.md#theorem).

## Lower bounds on the five-site blocks

The total loss on these blocks is at least
$$
                    |S(A)|+|K_1|+|K_2|-m .                    \tag{1}
$$
For $Q\in S(A)$ fix a disjoint witness $P$. A green label
forbids green on the opposite row of the grid, and red likewise
on the opposite column. Two nonblue labels therefore either
exclude one color on the grid or exclude both colors at a cell.
If the block is full, blue is unavailable on the grid, so the
only possibility is a monochromatic grid counted by $m$.

On $K_1$ at least two cells allow neither green nor red.
Two blue labels on a disjoint witness allow blue in at most
one grid cell, since such a cell must contain both indices.
Using blue there also loses the complementary site. Thus the
block costs at least two. On $K_2$ all four cells allow neither
green nor red, and a blue label on a disjoint witness allows
blue in at most two cells. This costs at least three. Both
$K_i$ lie in $S(A)$, proving (1).

## Counting the extensions

For each split let $a_\sigma$ count its sides in $A$ and
$l_\sigma$ its loss among the eight extensions. Then
$$
     l_\sigma+s_\sigma+t_\sigma\ge5-a_\sigma,\qquad
     l_\sigma+t_\sigma\ge1+a_\sigma .                       \tag{2}
$$
Here is the complete arithmetic check. Opposite sides together
use at most two greens and two reds. Blue on both sides must
occur once on each, at the same index. Order the sides by
nonincreasing $u$. The code lists all possible counts under
these necessary conditions, including the cases of equality
in both inequalities.

```python
from itertools import product
tight = set()
for u, v, b, c in product(range(5), repeat=4):
    if u < v or u+v > 4 or u+b > 4 or v+c > 4 or (b*c and b+c > 2):
        continue
    def score(i,j):
        if (u >= i and c >= j) or (v >= i and b >= j):
            return 2
        return int(u >= i or max(b,c) >= j)
    s, t = score(3,2), score(4,1)
    a = (u >= 2) + (v >= 2)
    loss = 8-u-v-b-c
    assert loss+s+t >= 5-a and loss+t >= 1+a
    if loss+s+t == 5-a and loss+t == 1+a:
        tight.add((u,v,b,c))
assert tight == {(2,2,1,1), (3,0,0,4), (3,1,0,3), (4,0,0,4)}
```

Writing $a=|A|$, the overall loss plus $m$ is therefore at least
$$
             |S(A)|+\max(95-a,a-5).                          \tag{3}
$$
Use both tests for the first term inside the maximum, and only
the second for the other. By Kruskal–Katona the shadow has size
at least $a$ up to $a=49$, and at least 49 from $a=50$ onwards.
Indeed the first 35 four-sets in colex order are on seven
points, where incidences give shadow size at least the family
size. The next 15 add the eighth point to the first 15 triples.
The minimum pair shadow sizes for one through fifteen triples
are $3,5,6,6,8,9,9,10,10,10,12,13,13,14,14$.

Only $a=50$ can give less than 95 in (3). If the total plus
$m$ is 94 then both bounds are equalities, so each split
is tight in both parts of (2) and $K_1$ is empty. There must
be 15 splits with two sides in $A$ and 20 with one side.
Each of the latter supplies a member of $E$ with opposite
side in $B_2$. These 20 members intersect one another since
$u+v\le4$ across a split. If two meet just once, the three
points of the second outside the first are disjoint from
the first and from the complement of the second. This puts
a triple in $K_1$. Thus the 20 members are 2-intersecting.
The Ahlswede–Khachatrian complete intersection theorem bounds
such a family of four-sets on eight points by
$\max(15,17,15)=17$. This contradiction finishes the proof.
