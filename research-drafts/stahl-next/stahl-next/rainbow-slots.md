# Extra points on the two sides at order 26

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a least-order saving at order 26 with weights supported on
five points, take any [rainbow pair and ordered exceptions](rainbow-exceptions.md#the-two-four-sets).
Some outside exception meets one of the two sides in **at least
two points**. This rules out all systems in which every exception
uses one point of each side and the remaining three places for
marks or earlier outside points. The result holds for every
choice of the ordered witnesses.

We first give tests that work at any order, including the case
of larger traces. We then rule out two group sizes by a direct
argument and the last size by a finite certificate.

## Two cycle tests

Write $X,B$ for the two sides, $T$ for the five marks and $R$
for the other ordinary points. Use the [notation and graph](rainbow-triples.md#notation)
from the singleton runs and trim the palettes to demand. A site
using only the $W+4$ names of $P$ will be called restricted here.

Let $Y$ be one of the two sides, $Z$ the other. For $D\subset R$
and $U\subseteq T$ with $|D|+|U|=7$, consider the graph on
$Y\cup D\cup U$ joining each $v\in D$ to all points there in its
exception $E_v$. Suppose the graph is a linear forest. Complete
its paths to a cyclic order on these eleven points. The stable
five-sets are restricted, since any indexed name would need a
prescribed edge. They form an odd cycle of length eleven, each
point appearing five times. Consequently they require at least
$e(U)+3$ names. This proves the following rules.

1. When $U=T-i$, every restricted site outside this ground with
   just the mark $i$ has palette $Z_i$. Indeed $Z+i$ and all
   these sites can use together at most $w_i+1$ names.
2. When $U=T\setminus\{i,j\}$, two disjoint restricted sites
   outside the ground, one with mark $i$ and one with mark $j$,
   are impossible. They would take $w_i+w_j+2$ names. Even
   **$X_i=B_i$ alone** is impossible. This common palette avoids
   the ground's stable sites by reading it on $Z$, and avoids the
   palette $Z_j$ by reading it on $Y$.

Suppose $D$ is independent and each of its exceptions meets $Y$
in just one point. These points are distinct by the
[ordinary completion test](rainbow-exceptions.md#independent-points-and-the-equality-case).
Thus for a linear forest it suffices that each exception meets
$U$ in at most one mark and no mark there is in three exceptions.
Each component then has at most one mark and is a path.

### Mixing one side with the outside points

A second useful test does not need the forest. Suppose a restricted
site $F+i$ uses four ordinary points in $R$. Off it, in $Y\cup R$
with the four other marks, we cannot find three disjoint restricted
sites with marked parts $\{a\},\{b\},\{c,d\}$ partitioning the other
marks. Otherwise these three and $F+i$ exhaust $P$. Replacing the
site at $a$ by $Z+a$ preserves disjointness and hence the palette.
The same holds at $b$. Now the original two palettes at $a,b$,
that of $F+i$ and those of $Y+c,Z+d$ are pairwise disjoint.
Read the first two on $Z$ against $Y+c$ and on the original sites
against $Z+d$. This requires $W+5$ names.

## Four groups of outside points

Assume for the rest of the proof that every $E_v$ meets each side
just once. Group the thirteen outside points by their point of $X$.
Two in one group must be adjacent, by the ordinary completion test.
Groups therefore have size at most four, since only three earlier
neighbors are possible. All four groups occur and their sizes are
$$
             (4,3,3,3),\qquad (4,4,3,2),\qquad (4,4,4,1).
$$
By the [singleton-run theorem](rainbow-triples.md#result), starting
at any $i$ takes a triple $I$ meeting three groups. In fact every
group of size four is met, since its last member has only the
other three as predecessors. It would be selected if none of
them were.

## A missing group with at least two points

Write $M$ for the group missed by $I$ and $x$ for its point of
$X$. On the ten remaining outside points $S=R\setminus I$ each
vertex has at most two predecessors in $S\cup(T-i)$ since it
has one in $I+i$. Repeatedly choose the latest remaining vertex
and remove it with all its remaining earlier neighbors in $S$.
The chosen set $Q$ has size four, since each step removes at
most three and no five are independent. It meets each group
once. The six discarded neighbors leave at most two incidences
of the $E_v$, $v\in Q$, with $T-i$.

For any $v\in M\setminus Q$, use the disjoint sites
$$
                I+x+i,\qquad (X-x)+v+j
$$
for $j\in T-i$ missing $E_v$. Both are restricted. In the first,
each available index has its point of $X$ outside the site and
the run excludes its other predecessors. In the second, $v$
needs $x$ or $j$ in its exception. Now use cycle test 2 on
$B\cup Q\cup(T\setminus\{i,j\})$. It works for every such $j$
unless the two incidences above are at a single vertex of $Q$.
Even then either of those two marks works if missing $E_v$.
Thus every $v\in M\setminus Q$ has at least two marks of $T-i$
in its exception.

Only the first vertex of $M$ can do this. Each other vertex has
an earlier neighbor there in addition to its predecessor in $I+i$.
Consequently $|M|\le2$, excluding $(4,3,3,3)$. In $(4,4,3,2)$
every run has to miss the same two-point group. Its first vertex
must have at least two marks outside **every** starting mark,
so has three marks and no ordinary predecessor. It would be
selected on starting with either of the other two marks.

## A singleton group

For $(4,4,4,1)$ number the groups $0$ through $3$, $4$ through
$7$, $8$ through $11$, and the singleton $12$. Use the given
order within each group. Point $12$ is missed by every singleton
run. The following finite test uses just the ordered graph and
the five subsets of vertices adjacent to the individual marks.
Neither the weights nor the actual assignment to the other side
are needed.

For every independent four-set $F$ take the following constraints.

* Its combined trace on the marks has at least two points, by
  [omitting one mark and pairing the others](rainbow-exceptions.md#independent-points-and-the-equality-case).
* If $F+i$ is independent, consider any independent triple $D$
  disjoint from $F$, one point per large group. If its marks
  satisfy the linear forest condition above with $U=T-i$, cycle
  test 1 on **both** sides gives $X_i=B_i$ by comparing with
  $F+i$.
* If the marks of $F$ satisfy the linear forest condition with
  $U=T\setminus\{i,j\}$, cycle test 2 prohibits $X_i=B_i$.

Run `leancap-run python3 -B rainbow_slots.py`. The
[checker](rainbow_slots.py) generates the allowed input clauses
and uses the [independent verification of unit propagations](local-thirteen.md#certificate-specification)
on the [certificate](local-certificates/rainbow-slots.txt.xz).
It checks 9,355 inputs and 33,668 derived clauses ending with
the empty clause. CaDiCaL generated the proof. Replay needs
only the Python standard library.

### Encoding

A total order is given by comparisons with cyclic triples excluded.
Each ordinary adjacency points toward the earlier vertex, and
within a large group each later vertex points to every earlier
one. Counting the within-group predecessors first, impose at most
$3-(x\bmod4)$ others at $x$, counting marks and outside neighbors
together. Break symmetry by ordering the first points of the
large groups and sorting the five mark columns lexicographically.
The five runs select $x$ exactly when neither the starting mark
nor any selected vertex is among its predecessors.

The remaining auxiliary variables need only hold when their stated
conditions hold. In particular `independent` is forced if no edge
occurs, and `forest` if also there is neither a repeated mark at
one point nor a mark at three points, considering only retained
marks. The tests skip combinations exceeding the predecessor
budget even before mark incidences are chosen. A `same` variable
for each $i$ records the common-palette condition. The last loop
imposes the three constraints above. This completes the proof.
