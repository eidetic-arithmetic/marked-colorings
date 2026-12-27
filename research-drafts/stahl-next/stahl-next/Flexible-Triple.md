# A transversal triple with at most one green single per row

**Jason Gray and Nick Etz** · Eidetic Arithmetic

Research draft with OpenAI Codex assistance in proof, verification and exposition.

## The result

Use three intersecting families of five-sets on twelve points. Suppose a triple $T$ meets every member of green. On the other nine points $U$, suppose that for each four-set $A$ **at most one** of the three extensions $A+i$, $i\in T$, is green. There is no restriction on which index is used or how often exceptions to the majority on $T$ occur.

**At least 90 sites are missed.** The bound is sharp by strict majorities on disjoint blocks of sizes three, three and five with one spare point, using the first triple as $T$.

In particular, if $ab$ is a transversal pair, let $D$ consist of the four-sets outside $ab$ having both extensions green. If all members of $D$ contain **one common point** $x$, use $T=abx$. No $A\subset U$ is a double, and $A+x$ is never green. This strengthens the [two-common-point result](Four-Point-Test.md#ninety-misses-with-two-points-common-to-the-doubles).

Hence in any strict improvement, each transversal triple of any color must have a four-set with two extensions in that color. After maximal extension there is at most one transversal pair in total by [the two-leaf theorem](Two-Leaf.md#theorem). If present, its [at least twelve doubles](Eleven-Inverse.md#twelve-doubles-are-necessary) have empty intersection.

## Two lists carry all the necessary inequalities

Put
$$
 H=\left\{e\in\binom U3:\text{all three extensions by pairs of }T\text{ are green}\right\},
 \qquad
 K=\left\{A\in\binom U4:\text{some extension into }T\text{ is green}\right\}.
$$
These lists are cross-intersecting. If $A+i$ is green and $e$ avoids $A$, then $e+(T\setminus\{i\})$ cannot be green.

Keep at most one of red and blue on each covered site, retaining their whole union. Test all five-sets in $U$. At each four-set $A$ test a demand for **two** red-blue sites among its three extensions, increased to **three** when $A\in J$. At each triple $e\in I$ test **one** among its three pair extensions. Use arbitrary lists $I,J$ of triples and four-sets respectively. A demand $d$ costs $(d-r-s)_+$ when red and blue cover $r,s$ sites of that row. Call the total cost $C(I,J)$.

If at most 89 sites are missed in the original problem,
$$
                 C(I,J)\le89+|H\cap I|+|K\cap J|.               \tag{1}
$$
Indeed each green single leaves at least two sites requiring red or blue. Outside $H$ at least one pair extension requires red or blue. With $I,J$ full, add a second test with $I$ full and $J$ empty. The sum is at most $178+2|H|+|K|$.

The [checker](two_leaf.cpp) proves the following for these demands.

* With both lists full, $C\ge145$ and the sum with the second test is at least 260.
* For each pattern in the [two-leaf list of cuts](Two-Leaf.md#the-short-list-of-inequalities), $C(I,J)\ge89+w$ with the indicated $w$, for every placement of the groups.

These are exactly the inequalities used in the [exhaustion of two cross-intersecting lists](Two-Leaf.md#reducing-to-69-pairs-on-eight-points). Enlarge $H,K$ to a maximal cross-intersecting pair. All necessary lower bounds on their counts survive enlargement, including $h+k\ge56$ and $2h+k\ge82$. The exhaustion replays unchanged and rules out every such pair. This proves the result once the demands have been checked. No realization of the enlarged lists by one green family is assumed.

## Shifts for an unspecified choice of positions

Apply [opposite shifts](Opposite-Shifts.md#opposite-shifts) to red and blue, first inside $T$, then within the groups of $U$ defining $I,J$ and their remainder. One may include all the sites on every tested row before shifting. The two lists stay disjoint as lists and each is intersecting.

Order $T$ as $a,x,b$ for red, reversed for blue. For both single and pair extensions the three choices form a chain in the shift order, namely
$$
                   a,x,b\qquad\text{or}\qquad ax,ab,xb .
$$
The red choices form an initial segment and the blue choices a final segment. The first shifts preserve all counts. At an ordinary shift between two rows the red counts become their maximum and minimum, the blue counts their minimum and maximum, and the segments persist. The two totals therefore stay between the original totals and have the same sum. Both rows have the same demand, so convexity of $t\mapsto(d-t)_+$ shows that cost cannot increase. This works simultaneously on repeated tests of the same rows. A minimum may thus be tested on shifted lists.

## Different representatives of one slot

Use $d$ abstract positions, called slots, for a row of demand $d\le3$. In the displayed chain let slot $j$ ($1\le j\le d$) have as red representative the $j$th site from the left and as blue representative the $(d+1-j)$th from the right. Take the whole bare site for either representative on a bare row.

After the shifts, a red segment of length $r$ can claim the first $\min(d,r)$ slots, blue the last $\min(d,s)$. In all, exactly $\min(d,r+s)$ slots can be claimed. Choose just one color for each claimed slot, independently in each repeated test. In particular for $d=2$ the red representatives are $a,x$ and the blue representatives $x,b$. The pair row of demand one uses $ax$ for red and $xb$ for blue.

Use the [two-color graph](Seven-Point-Traces.md#a-graph-for-an-arbitrary-two-color-residual-problem) with a vertex per color per slot. Join opposite colors of the **same slot**. Within one color test disjoint descendants of its own physical representatives in the full shift order, excluding a vertex also for a self-conflict. Any shifted serving of slots gives an independent set, since every descendant of a chosen site is in the same family. This implication suffices. We need no converse about arbitrary independent sets. For example, with demand two, red slot two and blue slot one both use $x$. The graph may allow both. An actual disjoint pair of lists cannot use both at that row, so this extra freedom can only increase the graph upper bound on served slots.

The [branch proof](Seven-Point-Traces.md#branching-by-whole-families-of-shifts) still applies. Two representatives of the same color in descendant order have nested sets of same-color conflicts, even if other slots use the same representative. In a branch containing an ancestor of a pivot one can insert all surviving descendants of the pivot. Each new insertion loses at most its one opposite slot vertex. The set of all same-color neighbors deleted is exactly that for the pivot. The [matching certificates](Seven-Point-Traces.md#short-matching-certificates) depend only on the resulting graph. The code uses `possible_slots` in [shift_graph.hpp](shift_graph.hpp), with the old fixed-site operation as the special case of identical red and blue representatives.

## Replay

Run with GCC and assertions enabled.

```sh
leancap-run g++ -std=c++17 -O3 -march=native -Wall -Wextra two_leaf.cpp -o /tmp/two_leaf
leancap-run /tmp/two_leaf --flexible
```

```text
cut certificates 27, placements 16052, graph calls 17062 + 55
large triple pairs 69, rooted nodes 2942287, tests of green pairs 19307
```

The original fixed-site mode without arguments still gives 37,232 and 65 graph calls with identical exhaustion counts.
