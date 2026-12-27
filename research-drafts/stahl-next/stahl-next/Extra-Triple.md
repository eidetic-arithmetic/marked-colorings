# One arbitrary row on a transversal triple

**Jason Gray and Nick Etz** · Eidetic Arithmetic

Research draft with OpenAI Codex assistance in proof, verification and exposition.

## The theorem

Let three intersecting families of five-sets on twelve points be given. Suppose a triple $T$ meets all the green sites. On the nine remaining points $U$, suppose at most one four-set $F$ has two or more green extensions into $T$.

**At least 90 sites are missed.** The exceptional row can have all three extensions green. As in the [case without an exception](Flexible-Triple.md#the-result), the choice of index at each other row may be arbitrary.

Thus if $ab$ is a transversal pair, and some point $x$ belongs to all but at most one of the doubles, use $T=abx$ to obtain 90 misses. In a strict improvement the doubles have at least two members avoiding each point, and every transversal triple in every color has at least two exceptional rows. The known bound of [twelve doubles](Eleven-Inverse.md#twelve-doubles-are-necessary) still applies.

## Paying for the exception

Use the [two lists and demands](Flexible-Triple.md#two-lists-carry-all-the-necessary-inequalities). In particular $K$ contains each four-set with at least one green extension, including $F$, and $H$ contains each triple with all its pair extensions green. These lists are still cross-intersecting. Suppose there are at most 89 misses. If there is no exceptional four-set the earlier theorem applies. Otherwise let $g=2$ or $3$ be the number of its green extensions.

For the test with triple list $I$ and four-set list $J$, use all bare sites as before and change the demands as follows.

| Row | New demand |
|---|---:|
| $F$ | $3-g+1_{F\in J}$ |
| Four-set disjoint from $F$ | $3$ |
| Other four-set $A$ | $2+1_{A\in J}$ |
| Triple disjoint from $F$ | $g$ |
| Other triple $e$ | $1_{e\in I}$ |

A four-set disjoint from $F$ cannot take green at any index, since at least two indices occur on $F$. For a triple disjoint from $F$, each green index of $F$ rules out the complementary pair of indices. Thus the new cost $C_g$ satisfies
$$
                     C_g(I,J)\le 89+|H\cap I|+|K\cap J| .       \tag{1}
$$
The demand on $F$ itself exceeds the number of nongreen positions by at most $1_{F\in J}$, already counted by $K$. The two simultaneous tests with full $I$ and respectively full and empty $J$ give the upper bound $178+2|H|+|K|$ on their cost sum.

## The same cuts

All [27 inequalities](Two-Leaf.md#the-short-list-of-inequalities) on the green lists remain necessary. Here is how to verify them by the [slot graph](Flexible-Triple.md#different-representatives-of-one-slot).

1. Number the 25 patterns in the array `cuts` from zero. At indices $4,5,17,19,20,22,24$, and also at index 10 for $g=2$, the **old** demand test has a lower bound of $89+w+(g-1)$. This is checked directly on the unrefined groups. Only the demand at $F$ could decrease in the table, by $g-1$. Thus $C_g\ge89+w$.
2. For every other pattern, split each group and the remaining points into their portions in and out of $F$. Test every feasible tuple of group sizes inside $F$. These account for all placements up to permutations in the old groups. Apply the graph directly to the table. This gives $C_g\ge89+w$ on each such placement.
3. Likewise check the two global inequalities directly on the table. The single test with full lists has cost at least 145, and the sum of the two simultaneous tests has cost at least 260. The latter uses separate slots for each test on the common rows.

All demands on a given row type remain constant under the shifts within the refined groups. Opposite shifts thus apply just as in the [flexible proof](Flexible-Triple.md#shifts-for-an-unspecified-choice-of-positions). For demand two on the chain of pairs $ax,ab,xb$ the red representatives are $ax,ab$ and the blue representatives $ab,xb$. Demand zero requires no vertices.

Combining these bounds with (1) gives every inequality used in the [exhaustion](Two-Leaf.md#reducing-to-69-pairs-on-eight-points), including $h+k\ge56$ and $2h+k\ge82$. One may enlarge the lists to maximal cross-intersection **after** deriving the inequalities. This need not preserve the exceptional row description, which is no longer used. The exhaustion rules out every pair.

## Replay

Use [the shared checker](two_leaf.cpp) with GCC and assertions enabled.

```sh
leancap-run g++ -std=c++17 -O3 -march=native -Wall -Wextra two_leaf.cpp -o /tmp/two_leaf
leancap-run /tmp/two_leaf --double
leancap-run /tmp/two_leaf --triple
```

| Green extensions at the exception | Graph tests | Single-test search nodes | Repeated-test search nodes |
|---|---:|---:|---:|
| 2 | 75 | 846,516 | 2,125 |
| 3 | 80 | 538,321 | 1,077 |

Each mode verifies 27 inequalities and 16,052 placements, then checks the 69 eight-point pairs, 2,942,287 rooted nodes and 19,307 green pairs. The original modes without arguments and with `--flexible` reproduce the earlier counts.
