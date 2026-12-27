# Four intersecting families on eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

The maximum union of four intersecting families of four-sets on
eleven points is **303**. Equivalently the minimum unmarked loss is
**27**. Take a star and on the ten remaining points take three
majorities on disjoint triples. The uncovered sets choose one point
from each triple and the remaining point.

Here is a computer-assisted proof. If one family lies in a star,
restrict away from its center and use the [ten-point
theorem](six.md#one-transversal-pair-and-the-unrestricted-ten-point-theorem).
Otherwise enlarge every family to a maximal intersecting family.
Suppose the union reaches 304. Take a largest family $F$ and put
$s=|F|$. Then $76\le s\le101$, the upper bound by
[Hilton–Milner](https://www.renyi.hu/~pfrankl/FP_Hilton_Milner170818.pdf).
Some other family $G$ has
$$
 |G\setminus F|\ge\left\lceil(304-s)/3\right\rceil\ge68,
 \qquad |G|\le s.
$$
We generate all such $F,G$ up to relabeling and test the two remaining
colors together, with no restrictions on their families.

The corresponding general union question in
[Inozemtsev–Kupavskii, Theorem 2](https://arxiv.org/html/2405.08797v2)
has a different order range. Writing $t$ for the number of families,
it requires $n>(2+\varepsilon)k^2+t$ and sufficiently large $n$.
Here $n-t=7$ at $k=4$.

## All large nonstars

[large_eleven.py](large_eleven.py) generates maximal nonstars with at
least 68 members. The covering number $\tau$ is the least size of a set
meeting every member. A member itself is a transversal. The bound
$m(4)\le64$ for $\tau=4$ is recorded in
[Frankl–Wang–Yang–Zhang, just after Corollary 1.2](https://arxiv.org/pdf/2610.37315#page=2).
Thus only two and three arise. [Frankl–Wang, Theorem 1.9](https://arxiv.org/pdf/2605.08603#page=3)
bounds $\tau\ge3$ families here by $13\cdot11-69=74$.
This suffices for $F$ but leaves open the second choice.

Write $I(A)$ for the triples meeting every triple of $A$ on a fixed
ground set. It reverses inclusions and $I^2$ is a closure operator.
To grow a closed set $A$, start with the empty set and repeatedly
adjoin a missing triple $x$ and take closure. Along the way $A$ grows
and $I(A)$ shrinks. For any closed target one can always choose $x$
from that target, so the closure stays inside the target. We may
therefore impose a lower bound on $|I(A)|$ and, when the two sides
are interchangeable, require $|A|\le|I(A)|$ throughout. These are the
tests in `Links.closed`.

After each step `relabel` replaces the state by a permuted copy.
Two points belong to the same cell if their transposition preserves
the family. These transpositions generate all permutations within
a cell. Order cells by degree and size, trying all permutations of
tied cells. Only equal images are identified. A continuation can
always be relabeled along with the current state.

### A transversal pair

Include all 36 sets through both points. At just one or the other
point take nonempty triple links $A,B$ on the other nine points.
Maximality gives $B=I(A)$ and $A=I(B)$, as in the
[ten-point generation](marked-ten.md#generating-the-large-families).
We need $|A|+|B|\ge32$, so orient $A$ to be the smaller and require
$|B|\ge16$. There are 1,913 closed states including the initial one.
After the size test and relabeling the resulting four-families there
are 272 representatives.

### A transversal triple

Let $a,b,c$ be a smallest transversal. All eight sets through all
three points are present. On the other eight points write $P,Q,R$
for the triple links meeting the transversal at just $a,b,c$,
respectively. Each is nonempty, and they are pairwise cross-intersecting.
Write $E(P)$ for the pairs meeting every triple in $P$. The sets
meeting the transversal at just $b,c$ have exactly the link $E(P)$
by maximality. Rotate the description for the other two links.

Thus $P$ consists of all triples meeting every member of
$Q\cup R\cup E(P)$. A pair in this condition can be replaced by all its
triple extensions, since a triple missing the pair misses some
extension. Consequently $P$ is closed. Moreover $J=I(P)$ contains
$Q,R$ and all triple extensions of $E(P)$. It has no common point
$x$, since then $x$ would belong to every pair in $E(P)$ and $a,x$
would be a transversal.

Choose $P$ maximizing $h(P)=|P|+|E(P)|$ among the three. Then
$$
 h(P)+h(Q)+h(R)\ge60,\qquad h(P)\ge20,\qquad |P|\ge13.
$$
For the last implication the forbidden pairs form the two-shadow of
the complementary five-sets of $P$. For $p=|P|=1,\ldots,12$,
Kruskal–Katona gives the following upper bounds on $h(P)$ by
subtracting the two-shadow size of the first $p$ five-sets in colex
from $p+28$.
$$
 19,16,16,17,18,19,16,16,17,18,19,19.
$$
Generate closed $J$ with $|I(J)|\ge13$. This gives 3,683 states
including the initial one, leaving 284 primary links after the
common-point and $h$ tests.

With $P$ fixed, make two copies of the list consisting of $J$ and
all pairs. A left and a right item conflict if disjoint and at
least one is a triple. The left choice is $Q\cup E(R)$ and the right
choice is $R\cup E(Q)$. The conflict rule follows by restoring the
transversal points. For example two pair items automatically share
$a$. Within each side all sets share one point. Maximality therefore
makes each side precisely all items compatible with the opposite side.

The function `cross` enumerates such closed pairs of total size at
least $60-h(P)$ with the smaller side first, interchanging $b,c$
if necessary. Start with all right items and the left items having
no conflicts. Adjoin a left item, discard its right neighbors and
include every compatible left item. Require the adjoined item to be
the least new item and the successive choices to increase. Choosing
the least missing item of a target left side always achieves this.
Twice the current right size must still reach the desired total.
Finally test nonemptiness of $Q,R$, the choice of largest $h$,
saturation of $P$ and absence of a transversal pair. This gives
21 representatives.

The script tests each output family against every four-set for
maximality and against all smaller candidates for covering number.

| Size | 68 | 69 | 71 | 72 | 73 | 74 | 75 | 77 | 80 | 83 | 86 | 89 | 92 | 101 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $\tau=2$ | 152 | 4 | 47 | 1 | 1 | 33 | 3 | 13 | 6 | 6 | 1 | 1 | 3 | 1 |
| $\tau=3$ | 14 | 1 | 5 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

## Placing two families

For each of the 31 possible first families, [eleven.cpp](eleven.cpp)
places the points of a second family in order by cell. Within a source
cell we need only consider nondecreasing target cell indices. Within
each target cell use the next unused point. Permutations within the
source and target cells justify both choices. Each completed member
of $G$ already in $F$ spends one unit of
$|G|-\lceil(304-s)/3\rceil$. Abandon a placement once this is exceeded.

There are 50,261 placements, including 44 with $\tau(G)=3$.
Of these, 818 leave at least 123 uncovered sets on some nine points.
Two colors there cover [at most 96](marked-nine.md#theorem), already
forcing 27 losses. Each remaining support has at most 178 vertices
since $s+\lceil(304-s)/3\rceil\ge152$.

## Finishing with two unrestricted colors

On the uncovered sets join disjoint pairs. The least possible loss is
the fewest vertex deletions making this graph bipartite. For the
forward implication assign any one serving color to each covered set.
For the converse take the color classes of a proper two-coloring.

More generally, for a remaining demand $d(S)$ charge
$(d(S)-2)_+$ and make $\min(d(S),2)$ copies at each site. Join copies
of the same site and all copies of disjoint sites. The same argument
works since the copies must get distinct colors.

[two_colors.hpp](two_colors.hpp) lets vertices have either singleton
lists $X,Y$ of opposite colors or full lists $Z$. The following
branches are exhaustive.

* For a prescribed vertex either delete it or keep it. Keeping it
  deletes its same-list neighbors and prescribes the opposite color
  on all flexible neighbors. If keeping costs nothing and prescribes
  nothing, deletion can be omitted.
* With no prescribed vertices either delete a maximum-degree vertex
  or keep it with one fixed color by symmetry. A graph of maximum
  degree at most one is bipartite.
* Prune by packing vertex-disjoint paths between prescribed endpoints
  whose colors violate parity. The checks use lengths one and three
  with equal colors, and length two with opposite colors. Each such
  path needs a separate deletion. The packing operates on copies of
  the lists and need not be maximum.

All 49,443 remaining graphs fail at budget 26, in 54,687,185 search
nodes. This proves the theorem.

## Replay

Run `leancap-run bash replay27.sh` for the preceding orders, then
`leancap-run bash replay11.sh` here with GNU C++17 and Python 3.10
or later. The latter regenerates the families and runs the placement
and deletion proof. It also runs [check_two.cpp](check_two.cpp),
comparing the two-color recursion with direct enumeration for all
1,024 labeled graphs on five vertices, all $3^5$ nonempty list
assignments and all six deletion budgets. Assertions are required.
