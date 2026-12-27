# One change on twenty-six points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

**In every antipodal two-coloring of the thirteen-sets on 26
points, more than $3/125$ of all starting sets admit a shortest
Johnson path to the complement with only one change.** This gives
a monochromatic geodesic of length twelve by the
[path equivalence](Cut-Paths.md#relation-to-instability-in-consensus).

The proof bounds an average for **arbitrary** two-colorings.
The key is to identify all even costs of at least two and all odd
costs of at least three. This preserves both parity and the exact
event that a path has only one change.

## The modified cost

Write $g(X,Y)$ for the minimum number of changes on a shortest
Johnson path between $X,Y$ in a two-coloring $h$ of the $m$-sets
of $2m$ points. Put
$$
      g^*(X,Y)=\min\{g(X,Y),\ 2+|h(X)-h(Y)|\},
      \qquad G_i^*=\mathbb E_{\operatorname{dist}(X,Y)=i}g^*(X,Y),
$$
with binary $h$ and uniform ordered pairs. On a shortest path
through $Z$ we have
$$
                     g^*(X,Y)\le g^*(X,Z)+g^*(Z,Y).               \tag{1}
$$
Indeed if no cost on the right has been reduced, concatenate.
Otherwise the right side is at least two and has the parity of
$g(X,Y)$, which suffices. In particular $g^*$ as a function of
the second endpoint satisfies the one-step hypothesis in the
[two-clique comparison](Two-Sphere-Rows.md#the-finite-comparison).

We prove
$$
                G_5^*<153/125\quad(m\ge13),\qquad
                G_{13}^*<369/125\quad(m=13).                       \tag{2}
$$
In the antipodal case $G_{13}^*$ is the mean of values one and
three. Hence the proportion attaining one exceeds
$(3-369/125)/2=3/125$, as asserted.

## Three steps in the middle

Take $m=13$. Apply (2) of the
[two-clique comparison](Two-Sphere-Rows.md#the-finite-comparison)
at radii $6,7,8$, using the
[quadratic coefficients](Twelve-Signs.md#a-quadratic-choice-on-the-two-cliques).
The [rational check](thirteen_signs.py) gives
$$
     G_8^*-G_5^*\le
      \max_{1\le a,b\le13} K_{ab}
      \sum_{r=6}^8\!\!\!
      \sum_{(i,j)=(a,b),(14-a,14-b)}
               \frac{\mathbb E|H_{i,r}+H_{j,r}|}{4}
          =\frac{28505}{56628}.
$$
The two terms in the inner sum are counted with multiplicity and
the two random variables in each term are independent. Splitting
at a uniform set at distance eight from a uniform start gives
uniform pairs at distances eight and five. Thus (1) yields
$G_{13}^*\le G_8^*+G_5^*$. The second part of (2) now follows
from the first.

## Five steps at either end

It suffices to prove the first part of (2) at $m=13$ for arbitrary
colors. For $m>13$ restrict to sets containing a fixed $(m-13)$-set
and avoiding another disjoint one. All shortest paths between sets
in the restriction stay there. A uniform restriction and uniform
ordered pair at distance five inside it give a uniform such pair
on the original layer.

Use the [five-cube test](Thirteen-Cubes.md#the-two-finite-inequalities)
with [these coefficients](thirteen_signs.txt) in the
[same format](Thirteen-Cubes.md#integer-replay).
In (5) of that test $a_0=a_1=0$. In (6) replace
$a_2 M_1+a_3 M_2$ by the mean $\sum_u v_u/16$ over the opposite
pairs of the five-cube, using $v_u=g^*(X,Y)$ for that pair.
The first line of coefficients is now four zeros. The
[individual constraints](Thirteen-Cubes.md#individual-diagonal-constraints)
remain valid since the costs have the same parity and can only
decrease. The test adds the upper bound $v_u\le2+|h(X)-h(Y)|$.
No costs in the four-face tables have to be modified.

The two [nonnegative averages](Thirteen-Cubes.md#two-nonnegative-averages)
are valid for arbitrary colors here. In the complementary reading
for $Q_6$ use the coloring $T\mapsto h(T^c)$ with the core on
the other side of the six points. This is another fixed coloring
to which the same square calculation applies. For the comparisons
of signs and of their edge differences we now allow **all** levels,
since the signs need satisfy no complement rule.

Averaging (5) and the modified (6) as in that test and using the
[distance multipliers](Twenty-Points.md#distance-averages-on-a-slice)
gives
$$
 G_5^*\le
  b_0+\max_{0\le j\le13}\sum_{i=1}^5 b_i B_i(j;13)
   +\max_{0\le j\le12}\sum_{i=1}^4 c_i B_i(j;12)
   +2/1000 <153/125.
$$
The last comparison, like the two finite tests, is checked with
integers. The modified five-cube test subtracts
$30\sum_u v_u$ after clearing denominators by 480.

## A consequence in dimension fourteen

If an antipodal signing on fourteen-sets has no such one-change
path, **each pair of points** $i,j$ must give a change on more
than $6/125$ of the edges exchanging them. Indeed restrict to sets
containing $i$ and avoiding $j$, a layer of dimension thirteen.
For a uniform start there, append the exchange of $i,j$ after
reaching its complement in that layer. This is a shortest path
to the full complement. If the last exchange changes color, the
restricted cost must be even and at least two. Otherwise it must
be odd and at least three. The modified costs are therefore two
and three respectively. Since the last exchange is uniform among
edges of this pair, (2) proves the claim.

## Replay

Run from this folder with assertions enabled.

~~~sh
python3 -B thirteen_signs.py
# 28505/56628
g++ -O3 -std=c++17 thirteen_cubes.cpp -o /tmp/thirteen-cubes
leancap-run /tmp/thirteen-cubes --clipped < thirteen_signs.txt
# spectrum OK
# six points: 690 orbits, least slack 2878358664528
# four-cubes: 222 sign orbits, 17109811 markings
# five-cubes: 648843 representatives, 2556550 lists, least slack 479759301336
~~~
