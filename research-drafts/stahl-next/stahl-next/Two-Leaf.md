# Ninety misses from two transversal pairs through one point

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

Take three intersecting families of five-sets on twelve points.
Suppose one family, green, meets both $ab$ and $ac$ in every
member, where $a,b,c$ are distinct. Then at least **90** sites
are outside the union.

This is sharp. Use strict majorities on disjoint blocks of sizes
three, three and five, with the green block $abc$. A miss uses
one point of each triple, two points of the five-block and the
remaining point.

Consequently, **after maximal extension of each family**, any
strict improvement on 90 requires at most one transversal pair
in total, counting it separately for each color in which it
appears. Indeed two transversal pairs of a single maximal family
meet, since each forces all its extensions into the family and
disjoint pairs have disjoint extensions. For pairs in different
families use the [disjoint-pair theorem](Grids-Complete.md#the-theorem)
or the [overlapping-pair theorem](Shared-Pair.md#a-sharp-105-on-twelve-points).

## Two disputed layers

Suppose there are at most 89 misses. Let $U$ be the nine points
outside $abc$. Green may take every site containing $ab$ or $ac$.
These sites meet every member of any family satisfying the two
pair conditions. The rest of green has the form
$$
             bc+t\quad(t\in H),\qquad a+D\quad(D\in K),
$$
where $H$ is a family of triples of $U$ and $K$ a family of
four-sets of $U$. They must be cross-intersecting, meaning
each member of one meets each member of the other. This is
the only remaining restriction. Enlarge to a maximal such pair.
Then each family consists of **all** sets of its size meeting
every member of the other. Write $h=|H|$ and $k=|K|$.

Use the 378 base sites consisting of the five-sets on $U$ and
the extensions of its four-sets by either leaf $b,c$. Green
cannot cover any of these. A test also includes all $bc+t$ with
$t$ in some specified list $I$ and all $a+D$ with $D$ in a list
$J$. If red and blue alone must miss $89+w$ tested sites, then
$$
                 |H\cap I|+|K\cap J|\ge w.                    \tag{1}
$$
The [checker](two_leaf.cpp) proves such bounds by the
[two-color graph](Seven-Point-Traces.md#a-graph-for-an-arbitrary-two-color-residual-problem).
In particular, using both disputed layers in full gives at least 145
two-color misses. Counting the sites avoiding $a$ twice gives
at least 260 weighted misses. At most $2\cdot89$ of the latter can remain
uncovered. Thus
$$
               h+k\ge56,\qquad 2h+k\ge82.                    \tag{2}
$$

Here and in the other tests we shift red and blue only under
transpositions preserving all site multiplicities. For integer
weights repeat each site according to its weight. A copy in red
conflicts with the opposite blue copy of the **same index**.
Same-color descendant tests use the underlying sites, so closure
of a selected vertex includes all copies of its descendants.
Consequently an independent set still gives at least its size in
covered weight after closure. Conversely a shifted pair selects
one vertex per copy of every covered site. The branching proof
applies verbatim with all copies of a descendant in its down-set.

## Reducing to 69 pairs on eight points

Choose $x\in U$ to maximize the sum of the number of triples of
$H$ **avoiding** $x$ and the number of four-sets of $K$
**containing** $x$, breaking ties in favor of the second number.
Write $V=U-\{x\}$. On $V$ define
$$
\begin{array}{ll}
 M=\{t\in H:x\notin t\}, & L=\{e:x+e\in H\},\\
 N=\{t:x+t\in K\},       & P=\{V-D:D\in K,\ x\notin D\}.
\end{array}
$$
The sizes of $M,N$ are $m,n$, and $L,P$ have sizes $h-m,k-n$.
From twice the sum of the two inequalities (2),
$$
                  9(m+n)\ge6h+4k\ge276.
$$
The first inequality sums the scores over all nine possible
points. Hence $m+n\ge31$.

For a triple family $Y$ on $V$, let $B(Y)$ be all triples meeting
every member. Maximality gives $N=B(M)$, since $x+t$ already meets
every $x+e$. Put $A=B(N)$. Then $A\supseteq M$ and $B(A)=N$.
Thus $(A,N)$ is a maximal cross-intersecting pair of triples
on eight points, with size sum at least 31.

The checker lists these pairs up to relabeling and interchange.
For any cross-intersecting triple pair the sum of the two sizes
is at most 56, by counting edges from the first side in the
regular bipartite disjointness graph between two copies of the
triples. Hence the smaller side has size at most 28 and the
larger at least 16 in our list.

Start the smaller side empty. From a closed side $X=B(B(X))$
adjoin a triple and close again by $B\circ B$. Keep the result
if it is no larger than its partner and the partner has size
at least 16. Every desired smaller side occurs. When adding
its members the closure stays inside it and the partner keeps
the entire desired larger side. Each step strictly increases
size. To identify copies, order the point degrees and minimize
the triple mask over every permutation within the ties.
This gives 69 pairs with the required sum. Test both orientations.

## Recovering all links

Fix an oriented pair $(A,N)$. A member $J$ of $P$ represents the
green four-set $V-J$. It forbids from $M$ the triples inside $J$
and from $L$ the pairs inside $J$. Write $\partial_i P$ for the
family of $i$-sets inside members of $P$. The full conditions are
$$
 M=A-\partial_3 P,\qquad L=\binom V2-\partial_2 P,
 \qquad B(M)=N,                                              \tag{3}
$$
and $P$ consists of **all** four-sets of $V$ containing no
member of $M$ or $L$. Indeed the first two equalities give every
green triple compatible with $K$, while the other conditions give
every green four-set compatible with $H$.

The subroutine `extend` starts with $P$ empty, $M=A$ and all
pairs in $L$. Its moves adjoin one four-set $J$ and remove the
subsets of $J$ from $M,L$. Immediately include in $P$ every
four-set now allowed by $M,L$. This adds no new forbidden pair
or triple to the surviving lists. Retain only moves with $B(M)=N$.
Along a sequence building a prescribed solution, the current
$M$ always contains the final $M$ and lies inside $A$, so
$B(M)=N$ throughout.

For each orientation one may take the lexicographically first
list $P$ among equivalent solutions, ordering the four-sets by
numeric mask. Adjoin its least member not yet included each time.
The immediate inclusions remain inside the desired solution.
This justifies both order tests in the checker.

* The chosen $J$ must be the least of the newly included
  four-sets. Subsequent choices have larger indices.
* A transposition preserving $A$ also preserves $N$. If it fixes
  each earlier choice of generator, it preserves the current
  closure as a family. It cannot send $J$ to a smaller mask.
  Otherwise transposing the entire final list preserves all
  previously included members as a family and adds at least one
  new member earlier than $J$, contradicting the lexicographic
  choice. The checker keeps these transpositions until a generator
  separates their points.

## The short list of inequalities

Each row of `cuts` in [two_leaf.cpp](two_leaf.cpp) is
$(a_1,a_2,a_3,i,j,w)$. Use disjoint groups $U_1,U_2,U_3$
of the first three specified sizes inside $U$, with all other
points unrestricted. For an ordinary set $F$ put
$$
 d(F)=|F\cap U_1|+
 (a_1+1)\bigl(|F\cap U_2|+(a_2+1)|F\cap U_3|\bigr).
$$
Take in $I$ the triples whose bit $d(F)$ of $i$ is one, counting
from bit zero. Use $j$ similarly for $J$ on the four-sets. Each
row is proved by the graph once, then applied to every placement
of the groups. The order of the rows has no mathematical effect.

For example the rows $(0,0,0,1,0,11)$, $(1,0,0,3,2,26)$ and
$(1,0,0,3,1,26)$ give
$$
                 h\ge11,\quad h+n\ge26,\quad h+|P|\ge26,
$$
using $\{x\}$ for the single point. These allow early rejection.
Once either of the first two inequalities fails it stays false, since $h$
decreases and $n$ is fixed. So do $m+n\ge31$ and the weaker
average requirement $9(m+n)\ge6m+4k$ once violated, because $m$
decreases and $k$ increases. Check the full average, the tie rule
for $x$ and all the inequalities at every candidate.

One more pruning test in `could_reach` uses (2). Given the
current $M,L$, try greedily to assign each possible further
four-set $J$ to a distinct member it would delete from $M$ or
$L$. If $u$ of the candidates go unassigned, then $h+k$ can
increase by at most $u$. Indeed every newly included assigned
four-set deletes its own distinct witness. This counts even the
immediate inclusions, since every new member of a prescribed
extension is among the candidates. On the unassigned candidates
repeat with a fresh copy of $M,L$. If $v$ candidates are still
unassigned, $2h+k$ can increase by at most $v$, by charging each
deleted member at most twice.

## Replay

Run in this directory with GCC and assertions enabled.

```sh
leancap-run g++ -std=c++17 -O3 -march=native two_leaf.cpp -o /tmp/two_leaf
leancap-run /tmp/two_leaf
```

The replay checks the graph inequalities with
[the shared graph checker](shift_graph.hpp), then checks the
exhaustion independently of any other classification.

```text
cut certificates 27, placements 16052, graph calls 37232 + 65
large triple pairs 69, rooted nodes 2942287, tests of green pairs 19307
```

All 19,307 tested placements of the green families fail a certified
inequality. Repetition of equivalent placements is harmless. This
excludes the assumed 89 misses.
