# Two details in the order-fifteen proof

**Jason Gray and Nick Etz**

Research and verification assisted by OpenAI models.

These are insertions in the proof at [the audit input](https://github.com/Jason1649/Math/tree/6eefe3779/research/marked-coloring-costs/stahl-next). They do not change the numerical tests. The first separates a short list before a charge is used. The second protects an unassigned mark when a matching selects a deletion.

## Short lists at a marked center

In [the last double-center distribution](strict-lists.md#four-triples-and-complementary-pairs), the ground has five marks and ten ordinary points. Seven large classes and four medium classes must meet all 126 complementary pairs of ordinary sites. The one other class is intersecting and so misses at least one member of each pair. All the large and medium centers used here are marked.

There is a proviso in the [fifteen-point size bound](wide-fifteen.md#theorem). At charge at most 281 it gives a common triple when there are **at least four** exceptions. The proviso matters even for maximal intersecting families. On $0,\ldots,14$ take the three sets
$$
                       01234,\qquad 01235,\qquad 01678
$$
and all five-sets through 14 meeting all three. The latter number
$1001-3\binom94+\binom84+2\binom64-\binom54=718$.
This gives 721 members and charge 280. Point 14 is the unique maximum-degree point since any other degree is at most $\binom{13}3+3$. The three exceptions share only two points. A missing site through 14 misses an exception. For any other missing site choose a point of each exception outside the site, add 14 and complete to a disjoint five-set. This proves maximality. It is a counterexample to omitting the proviso in this inference.

If any medium class has at most three exceptions, or is in a triangle on marks, the required number of pairs is already impossible. The [large-class table](two-surpluses.md#charges-before-choosing-a-center) allows at most seven ordinary sites per large class and each other medium contributes at most $\binom72+2=23$. Thus all eleven classes together meet at most $3+3(23)+7(7)=121$ pairs. In the remaining case the proviso holds. Each medium charge is at least $274+8b$ for $b=0,1,2$ outliers according to the thresholds $275,282,305$. The [four-triple count](strict-lists.md#four-triples-and-complementary-pairs) therefore applies with at most 46 additional errors, giving $78+46<126$.

## Keeping the unavailable point

At [nine small classes with no surplus](filled-units.md#halls-condition-at-nine-and-ten), there are three unassigned unit marks. If one of them, $v$, has no offering class, deleting the other two gives six prescriptions on thirteen points. At least four are pairs. Every pair is on full points, so $v$ is in none. Deleting a full point now requires five of the six classes, while deleting $v$ would require **all six**. Consequently the [one-deletion lemma](filled-units.md#a-matching-for-five-of-six-prescriptions) needs its strengthened form with $v$ protected.

In that lemma each pair degree is at most two and at most two points have degree two. Deletions on the pair graph always avoid $v$. A single triple always admits a deletion away from $v$. With intersecting triples one can use a common point away from $v$ if this leaves at most one collision between distinct pairs. When both collisions lie in the pair graph, the path arguments in the lemma still work. In particular two common points outside the paths can be **matched** even when one is $v$.

This leaves one collision, with the two triples meeting only at $v$. Delete the middle of the two-edge path and match the two isolated pairs. If neither triple can also be hit, each takes one point of each isolated pair. Write these pairs as $p_1p_2,q_1q_2$ and the triples as $vp_1q_1,vp_2q_2$. Delete $p_1$ instead and match $vp_2,q_1q_2$ and one path edge. This hits five prescriptions and does not delete $v$. Thus the four outliers and at most five retained entries of one large list still contradict [ten losses](ten-losses.md#theorem).

## Independent check

Run `leancap-run python3 -B fifteen_repairs.py`. The [checker](fifteen_repairs.py) constructs the charge-280 family and tests intersection and maximality. For the strengthened lemma it fixes $v=12$. Up to relabeling the pair components are disjoint edges supplemented by one of the following possibilities.

* No other component.
* One or two paths of length two.
* One path of length three.
* One doubled edge.

A cycle of length at least three would use at least three vertices of degree two. Each allowed pattern has room for its vertices outside $v$. Try every multiset of remaining triples, including triples through $v$, and each possible deletion other than $v$ until a matching succeeds. Branch on every edge of the first unhit row, allowing one ignored row, and count a repeated edge only once in the matching. There are $5\binom{287}2=205205$ instances with four pairs, $5\cdot286=1430$ with five, and five with six.
