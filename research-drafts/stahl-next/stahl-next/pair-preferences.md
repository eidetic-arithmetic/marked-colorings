# Opposite preferences at pairs with one outside name

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The lists and the graph

Use the [five marked points](five-palettes.md#theorem) $T$,
the $W+1$ names $L$ at $T$ and the remaining names $O$.
Write $C(S)$ for the chosen palette at a site $S$. For this
result and [filling the squares](five-squares.md#theorem) take
$$
 Y(A)=\bigcup_{\substack{S\subseteq T\cup A,\ |S|=5\\
                         |S\setminus T|\ge2}}(C(S)\setminus L).
$$
In words, count
outside names only at sites with **at least two ordinary points**.
All sites have exactly the demand. As usual $M_I(D)$ denotes
the palette at triple $D$ with marked pair $I$.

Fix one outside name $a$. Use the family $\mathcal H_a$ of
triples with $Y(D)\subseteq\{a\}$. At an ordinary pair $F$ with
$Y(F)\subseteq\{a\}$ put
$$
 P_I(F)=(L\cup\{a\})\setminus
             \text{palette at }F+(T\setminus I).
$$
Thus $M(D)=P(F)$ whenever $D\in\mathcal H_a$ avoids $F$.
Say $F$ is positive if $P(F)$ uses $a$ in at least one entry,
negative otherwise. A negative pair uses $a$ at all ten actual
sites with three marks.

Take vertices the pairs $F$ with $Y(F)=\{a\}$. To join
disjoint $F,G$ require the following data.

1. For some $x$ outside the pairs, $F+x,G+x\in\mathcal H_a$.
2. For some outside name $b\ne a$, there are disjoint triples
   $B=F+v,C=G+u$ both with list $\{a,b\}$. Each has a disjoint
   four-set with the same list. These four-sets need not be
   disjoint from one another.

In particular $u,v$ differ from $x$. The tuple $P(F)=M(G+x)$
is adjacent to $P(G)=M(F+x)$ in the
[graph on tuples](tuple-graph.md#theorem). At every column
$$
                 M_I(C)\subseteq P_I(F)\cup\{b\},
                 \qquad M_I(B)\subseteq P_I(G)\cup\{b\}.       \tag{1}
$$

Call a vertex prescribed if it is negative and some **empty**
pair, meaning one with $Y=\varnothing$, is disjoint from it.

## Theorem

If $\mathcal H_a$ is intersecting, the pair graph admits bits
opposite on every edge and **zero at every prescribed vertex**.
On every represented special tuple one can keep the
[special decision](five-bridges.md#a-decision-on-each-triple).

The graph is bipartite by the tuple theorem. Moreover in one
component vertices in opposite parts have tuples differing in
[every entry](tuple-graph.md#opposite-parts-differ-in-every-entry).
We prove that no simple odd path has both ends prescribed.

## Two steps from a prescription

A full triple such as $B$ or $C$ cannot use $a$ in every entry
of $M$, and likewise for $b$. Indeed every site counted on an
opposite four-set uses at most three marks. A disjoint marked
pair at the triple would exclude that name throughout the
opposite list. On the other hand if the triple avoids an empty
pair $H$, every entry contains $a$ or $b$, by the complementary
site on $H$.

On any edge with both vertices negative, **each empty pair
meets both vertices**. Indeed $B,C$ omit $a$ in their entries
by (1), so each meets the empty pair. Hence the empty pair
avoids $x$. Both $F+x,G+x$ also omit $a$ in their entries and
must meet the empty pair. This proves the assertion.

Suppose $F$ is prescribed and adjacent to $G$. Thus $G$ is
positive. We claim **every neighbor of $G$ is negative**.
If $P(G)$ uses $a$ in all entries this follows immediately
from compatibility. Otherwise an empty pair $H$ avoiding $F$
must contain $x$, since $M(F+x)=P(G)$ does not use $a$ everywhere.
Also $C$ meets $H$, since $C$ omits $a$ in all entries and
cannot use $b$ everywhere. Thus $B$ misses $H$ and every entry
on $B$ contains $a$ or $b$.

For another neighbor $R$ of $G$, write $P(R)=M(G+y)$ using the
point $y$ on that edge. If $y\notin F$ then $P(R)=P(F)$.
Otherwise the pair $(F+x)-y$ lies in the shadow of $\mathcal H_a$
and avoids both $G+y$ and $C$. Therefore
$M_I(C)\subseteq P_I(R)\cup\{b\}$. If $a\in P_I(R)$, then
$b\in M_I(C)$ by size. Every marked pair $J$ disjoint from $I$
now has $a\in M_J(B)$, hence $a\in P_J(G)$. This contradicts
compatibility on the edge $GR$. This proves the claim.

In particular odd paths of lengths one and three between
prescribed vertices are impossible.

## A path of pairs

Consider a simple path $F_0,\ldots,F_l$ with chosen points
$x_i$ at its successive edges $F_i F_{i+1}$. Use the following
triples from $\mathcal H_a$, recording the index of their tuple.
$$
        (F_i+x_i,\ i+1),\qquad (F_{i+1}+x_i,\ i).             \tag{2}
$$
They are pairwise intersecting. For each pair in their shadow,
identify the indices at **all** triples avoiding that pair.
Every identification is a true equality of tuples, by the
complementary palette there. Opposite parities cannot be
identified.

There is a further restriction on disjoint vertices in the
same part of the path. Suppose $F_i,F_j$ are such vertices.
At any step incident to $F_i$, with other end $F_k$ and
chosen point $x$, the two triples at $F_i$ are $F_i+x$
with tuple $P(F_k)$ and a full triple $F_i+u$ with entries
contained in $P(F_k)$ plus the spare name $b$ of that step.

Both triples must meet $F_j$. For the first this follows from
$P(F_j)\ne P(F_k)$. If the full one missed $F_j$, its entries
would also be contained in $P(F_j)$ plus $b$. Since the two
tuples differ in every entry, the full triple would use $b$
in every entry, impossible. Thus
$$
              F_j=\{x,u\}.                                    \tag{3}
$$
In particular there is at most one such $F_j$ for $F_i$, and
at every incident step the point $u$ given by (3) avoids $F_k$
and $F_i+u$ is different from every triple in (2).

## Short path check

Here is the entire finite part of the proof. Run
`python3 -B pair_paths.py` using [pair_paths.py](pair_paths.py).
It checks just the preceding conditions on pairs, points and
indices. No weight or palette sizes enter the enumeration.

* Start at $01,23$ with extra point $4$. At each step choose a
  fresh pair vertex disjoint from the last, then one point outside
  the two vertices. Introduce previously unused points in order of
  first appearance. Up to two can be new at the pair and up to
  one at the extra point. All other labels are retained.
* After each step test intersection and the identifications from
  (2), then the restrictions from (3). These tests are necessary
  on every initial segment. Each row below counts the lists
  retained before any test at the ends of the path.
* At lengths five and seven, prescribed ends require indices
  $0,2,l-2,l$ to be negative and $1,l-1$ positive by the
  two-step claim. Count the lists where the identifications do
  not yet contradict this. At length nine instead count lists
  on which the indices have not all been identified within
  each parity.

| Length | Retained lists | Last count |
|---:|---:|---:|
| 5 | 240 | 4 |
| 7 | 324 | 0 |
| 9 | 1604 | 0 |

In each of the four remaining lists at length five the edge
$F_2 F_3$ has two negative ends. An empty pair avoiding $F_0$
must join $F_2$ to $F_3$. The script checks that all such choices
are themselves vertices of the path, which have nonempty list.

On a longer path every nine-step segment has the same tuple
at indices two apart. Thus the same holds throughout. The
two ends of an odd path cannot both be negative and have
positive neighbors. This proves the prescription assertion.
On components containing a special tuple all tuples are special,
by compatibility. Their original decisions give opposite bits
and a special tuple omitting $a$ uses just $L$, so its bit
is zero as required.
