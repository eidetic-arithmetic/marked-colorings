# A sharp twelvefold cover from the cycles of a five-clique

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The exact progression

Write $N(h)$ for the minimum size, with repetitions allowed,
of a multiset of five-sets on twelve points retaining at least
$h$ occurrences on every perfect matching. A matching retains
a set when the set contains no matched pair. Then
$$
                   N(12+16t)=52+66t\qquad(t\ge0).
$$
These are also the signed optima. The [uniform lower bound](Witt-Period.md#why-the-bounds-repeat-from-the-first-term)
and [constant Witt cover](Witt-Period.md#the-exact-density-obstruction)
reduce this to a **simple** cover of size 52 at twelve.

This settles the matching problem on this progression. In
particular one cannot strengthen the [marked lower bound of
52](Eleven-Deficits.md#the-bounds) by raising the abstract
twelvefold lower bound. Realizing the losses by intersecting
families imposes additional conditions.

## Construction

Use the ten edges of $K_5$ as points, together with two spare
points $p,q$. Take every five-set whose ordinary edges have
even degree at each vertex of $K_5$. There are

* 12 five-cycles,
* 15 four-cycles, each with either spare, giving 30 sets,
* 10 triangles, each with both spares.

These exhaust the possibilities since a nonempty simple graph
of even degrees is a union of edge-disjoint cycles and we have
at most five edges.

For each vertex $v$ write $U_v$ for the four edges at $v$.
The number retained on a matching $M$ is exactly
$$
             12+4\sum_{v=1}^5 [M\text{ pairs }U_v
                                        \text{ internally}].     \tag{1}
$$
Two different $U_v$ meet in one point, so at most one of the
indicators can hold. Each holds on $3\cdot105=315$ matchings.
There are 8,820 matchings retaining twelve and 1,575 retaining
sixteen.

## A sign calculation

Assign an independent uniform sign to each of the five
vertices. Give an ordinary point $uv$ the product of the signs
at its ends and give both spare points sign one. Write $s_i$
for the resulting point signs. The mean product of signs on
a five-set is one for even degrees and zero otherwise.

For a matching $M$ take the coefficient of $z^5$ in
$$
                   \prod_{ij\in M}\big(1+(s_i+s_j)z\big)
$$
and average over the signs. This counts exactly the retained
sets in our family. Complementing all vertex signs preserves
the point signs, leaving sixteen equally weighted choices.

* One choice has no negative points and contributes
  $6\cdot2^5=192$ before averaging.
* Five choices have four negative points, the stars $U_v$.
  Ten have six negative points, the cuts of type two against
  three. Whenever a matching splits the negative set it has
  at least two crossing pairs by parity. The product then has
  degree at most four.
* If the negative points are paired internally, a star gives
  the coefficient of $z^5$ in $(1-2z)^2(1+2z)^4$, namely 64.
  A cut of size six gives an even polynomial and contributes
  zero.

Division by sixteen proves (1). The [direct replay](cycle_cover.py)
also checks every matching without averaging.

## Prescribing the parity vector

More generally let $J$ be any even subset of the five vertices.
Take the five-sets whose odd-degree vertices are precisely $J$.
Multiply the product in the sign calculation by the product
of the vertex signs on $J$. Complementary sign choices still
agree, so the exact count becomes
$$
             12+4\sum_{v=1}^5(-1)^{[v\in J]}
                          [M\text{ pairs }U_v\text{ internally}].
$$
Each star is paired internally with probability $1/33$. Each
five-set is retained with probability $8/33$. Averaging the
last identity gives $52-|J|$ sites. For example the five
classes with $|J|=4$ each have 48 members and minimum eight
retained. The zero parity vector is the one attaining the
twelvefold optimum.
