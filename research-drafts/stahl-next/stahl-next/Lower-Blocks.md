# The largest class containing all the forced block choices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On sixteen points take disjoint blocks $K_i$ of sizes $g_i\ge2$
with $\sum_i(g_i-1)=6$. Write $U=\bigcup_i K_i$. Require an
intersecting five-family $F$ to contain **every** five-set inside
$U$ that avoids containing a whole block. For two or three blocks
of size at most five, the sharp upper bounds on $|F|$ are as follows.

| Block sizes | Compulsory members | Compatible five-sets | Largest intersecting family |
|---|---:|---:|---:|
| 5, 3 | 45 | 924 | 606 |
| 4, 4 | 48 | 840 | 444 |
| 2, 2, 5 | 60 | 798 | 606 |
| 2, 3, 4 | 72 | 609 | 444 |
| 3, 3, 3 | 81 | 504 | 291 |

No such family has a transversal pair. These conclusions apply to
the unique empty-core class in every [equality profile on the
complement of a deficient four-set](Lower-Deficient.md#the-equality-profiles).
Attainment here refers to the constraints on this one class.

## Pairing types by disjointness

For a five-set record the numbers taken from the blocks, in order.
For type $a$ the number of choices is
$$
  N_a=\binom{16-|U|}{5-\sum_i a_i}\prod_i\binom{g_i}{a_i}.
$$
A member must meet all compulsory sets. This is equivalent to
$\sum_i(a_i-1)_+\ge2$, since the maximum size of a set avoiding
whole blocks and avoiding the member inside $U$ is
$6-\sum_i(a_i-1)_+$. The same calculation for a pair shows it
cannot meet all the compulsory sets.

Let $p_a$ be the proportion of type $a$ used by $F$. Whenever
$a_i+b_i\le g_i$ for every block and the two outside parts fit,
$$
                              p_a+p_b\le1 .
$$
Choose a uniform disjoint pair of these types. Both marginals are
uniform by symmetry and at most one member belongs to $F$. This
works for repeated types and for any number of jointly disjoint
sets. The outside parts have at most two points apiece, with at
least seven available outside. We will pair equal amounts of type
counts. For example pairing $t$ units of $a$ and $b$ bounds their
contribution $t(p_a+p_b)$ by $t$.

## A block of five

All 606 sets taking at least three from the five-block are compatible
and intersecting. They include the compulsory sets since the other
blocks contribute at most two while avoiding whole blocks.

For sizes $5,3$ the remaining compatible types are $03,13,22,23$.
Pair all 240 units of $22$ with $31$ of size 240. Pair the other
$28+40+10$ units with $30$ of size 280. For $2,2,5$ the remaining
types are $022,122,202,212,220,221$. All $70+20+70+20+7+5$ units
can be paired with $003$ of size 210. Thus neither row exceeds 606.

## A block of four

For $4,4$ the compulsory types are $23,32$. Among the others pair
$04$ with $40$ and $13$ with $31$, and use $2p_{22}\le1$. Pair
the four units of $14$ with $30$ and the four of $41$ with $03$.
The remaining 108 units each of $30,03$ pair together. Hence at most
$48+(840-48)/2=444$ members occur. Take every set with at least
three points in the first block, all of type $23$, and just the
sets of type $22$ using a particular point of the first block.

For $2,3,4$ take every set with three or more points in the last
block, and every set using two there and at least two in the triple.
This family is intersecting and contains the compulsory types.
Pair the remaining compatible types with it as follows.

| Types outside this family | Total size | Type used for comparison | Available |
|---|---:|---|---:|
| 030, 031, 130, 131, 230 | 72 | 003 | 84 |
| 220, 221 | 33 | 013 | 84 |
| 202, 212 | 60 | 022 | 126 |

This proves optimality at $609-165=444$.

## Three triples

The 81 compulsory members have type $221$ in some order.
For each choice of one distinguished block, listed last, there
are two further groups of compatible types.

* Sets containing the distinguished block and taking at most
  one from each other block have types $003,013,103,113$,
  respectively $21,21,21,9$ choices.
* Sets avoiding that block and taking at least two from each
  other block have types $220,230,320$, respectively $63,3,3$
  choices.

These six groups partition the remaining sets. Pair $220$ with
$013,103,113$ and twelve units of $003$. Pair $230,320$ with
six further units of $003$. Across all three choices of distinguished
block there remain three units each of a full triple with two outside
points. These three types admit **jointly disjoint** representatives,
so their proportions sum to at most one. Thus
$$
                            |F|\le81+3\cdot69+3=291 .
$$
Take the compulsory sets, the first group for one distinguished
block and the second groups for the other two. All added sets
meet the chosen block at least twice, and every compulsory set
meets each added set. This attains the bound.
