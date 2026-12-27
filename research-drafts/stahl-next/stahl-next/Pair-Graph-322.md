# Excluding all class-preserving exchanges at type 322

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The result

Partially color the five-sets on twelve points with three colors,
different on disjoint sets. Assume the
[exterior condition](Isolated-Exteriors.md#the-theorem).
At a miss $C$ label every exterior pair by the color of the five
remaining exterior points, blank at a miss. A rainbow triangle
makes $C$ active. At every active $C$ each vertex must see
exactly two labels and pairs missing different labels must be
labeled. Group vertices by their missing label. Write the sizes
as $511,421,331,322$, calling all except $511$ large.

Assume at each large active $C$ and each $x\in C$ that the
points $t$ with $C-x+t$ **active** lie in one class, if any.
Make no assumption at $511$ or for exchanges to inactive misses.

**If there are at most 89 misses, every active neighbor of a
$322$ has type $511$. The exchange is in the triple at the
$322$ and in the five-class at the $511$, with the two other
classes changing support entirely.**

Consequently [ninety with singleton swaps](Singleton-Exteriors.md#the-theorem)
continues to hold with the singleton requirement only at
$421,331$, and the present one-class requirement at $322$.
The last section gives the transfer, including the case of
exchanges to $511$.

## The component and its two lower bounds

Take $C$ of type $322$. A swap from $C$ to $C'=C-x+t$ is
called preserving when $t$ is replaced by $x$ in the same
exterior class and the others stay unchanged. Use first
the [two alternatives](Active-Only-Swaps.md#two-alternatives-for-an-active-exchange).
The missing label at $x$ in $C'$ is that at $t$ in $C$.
Call this color $i$. If one of the other two classes shares
a point across the swap, the other class at $C$ must survive
entirely. Indeed a change of a point there forces an active
exchange to that point by the proof cited, violating the
one-class requirement at $C$. Applying this again, both
classes survive entirely. Each has size at least two, so
$C'$ is large and the reverse argument gives equality.
If there is no shared point, the supports of the two other
classes at the two ends are disjoint, since a point cannot
switch directly between the two. Only six positions are
available. The original support has size at least four and
the new one at least two. This gives precisely the $511$
alternative of the theorem.

Take a component $J$ of preserving swaps through $C$. For a
transversal $T$ of the three classes at a member, write $B$
outside that member and $T$. The extensions $B+t_i$ have
colors $i$ at the representatives $t_i$.

**For $x$ in the member, $B+x$ has color $i$ exactly when the
exchange $x\to t_i$ is a preserving swap. Otherwise, if there
is no such swap in any color, $B+x$ is missed.**
Indeed such a color forces the swap by the two other
representatives, with shared classes excluding the $511$
alternative. The converse follows by the new exterior labels.

This gives the [swap product](Full-Factor.md#the-product).
For clarity, swaps $x\to t_i,y\to t_j$ of different colors
use different deletions and commute. Choose a transversal
containing both targets. After either swap, $B$ is unchanged
and the colored extension for the other swap remains, so it
too is preserving. Reversing gives exact preservation of the
other available swaps. Thus paths can be ordered by color,
realizing every combination of the three exterior classes
that occur individually. Their supports $S_i$ are disjoint.
With $s=(3,2,2)$, $|S_i|=s_i+b_i$ and $R$ the remaining
$r=5-\sum b_i$ points, the exteriors are precisely
$$
                P_1\cup P_2\cup P_3,\qquad P_i\in H_i
                      \subseteq\binom{S_i}{s_i}.
$$
Each $H_i$ covers its support and is connected by exchanges.

Write $D_i$ for the lower shadow of $H_i$ and $G_i$ for its
neighbors by one exchange outside $H_i$. Write $f_i,d_i,g_i$
for these three sizes in the order $H_i,D_i,G_i$. Two facts
will be used together.

* Every set taking $H_i$ in block $i$ and $D_j$ in both
  other blocks has color $i$, by the labeled cross pairs.
* Besides the members of $J$, all sets taking $G_i$ and
  the other two $D_j$ are missed. Also all sets taking
  $D_j$ in every block and one point of $R$ are missed.
  Indeed these are the sites $B+x$ above with no preserving
  swap to a representative. In the first family $x$ belongs
  to $S_i$, so preserving swaps to the other two blocks
  are impossible by the product.

Use a separate count for each profile of sizes in the four
blocks. Take the maximum at a repeated profile. Thus the
entries in the count are
$$
 \begin{array}{c|r}
 (b,r)&\prod f_i\\
 (s-\mathbf1+e_i,0)&g_i\prod_{j\ne i}d_j\\
 (s-\mathbf1,1)&r\prod_jd_j .
 \end{array}
$$
Apply [the block sizes](Component-Certificate.md#the-block-sizes)
to these same families, there written as complements. The
bounds on $d_i,g_i$ need only coverage and connectivity.
For all $0\le b_i\le5$ with $1\le\sum b_i\le5$, $b_2\ge b_3$,
and $b_i+1\le f_i\le\binom{s_i+b_i}{s_i}$,
the short [size calculation](pair_graph_322.py) gives exactly
the following rows with lower bound at most 89. The middle
column counts size triples, and the final column gives
necessary restrictions used below.

| $b$ | Count | Minimum | Restrictions |
|---|---:|---:|---|
| 010 | 2 | 75 | $f_2=2,3$ |
| 020 | 3 | 78 | $4\le f_2\le6$ |
| 022 | 1 | 84 | $f_2=f_3=6$ |
| 030 | 4 | 70 | $7\le f_2\le10$ |
| 031 | 5 | 75 | $f_2\ge8$ |
| 032 | 14 | 60 | $f_2\ge6$ |
| 040 | 8 | 51 | $f_2\ge8$ |
| 041 | 14 | 45 | $f_2\ge8$ |
| 050 | 14 | 21 | $f_2\ge8$ |
| 140 | 13 | 54 | $f_2\ge11$ |
| 311 | 2 | 81 | $f_1=7,9$, $f_2=f_3=3$ |
| 500 | 12 | 56 | $f_1\ge45$ |

## When the triple varies

For $b_1>0$ the shadow $D_1$ contains two disjoint pairs
since two distinct triples occur. The other two shadows
are whole singleton layers. Consequently all $H_i$ must be
intersecting, since otherwise the first fact above supplies
disjoint sets of the same color. This eliminates $140,500$
by Erdős–Ko–Rado, with bounds 5 and 21 respectively.

At $311$ the family $H_1$ consists of 7 or 9 triples on six
points. Since the $G_1$ profile contributes $9g_1$, we have
$g_1\le9$. There are at least 4 or 2 triples respectively
outside both $H_1$ and $G_1$. All their pairs are absent
from $D_1$. By Kruskal–Katona $d_1\ge9$ or $10$, so at most
6 or 5 pairs are absent. Hence two such outside triples
share a pair, since otherwise each consumes three distinct
absent pairs. Their union forbids five pairs among four
points. A triple avoiding those pairs must take either
both remaining points and one of the four, or just one
remaining point with the sole permitted pair. This gives
at most six triples for $H_1$, a contradiction.

## Two varying graphs

For $b_1=0$ write $A=S_1$ for the fixed triple and regard
$H_2,H_3$ as graphs on $S_2,S_3$. They have no isolated
vertices. First suppose $b_3>0$. A five-set taking one
point of $A$ can only have color 1 or be missed whenever
its complement contains an edge of each graph. Indeed the
two remaining points of $A$ and those edges permit disjoint
witnesses against each of colors 2 and 3, one witness per
color. Here disjointness refers to the given five-set.
Thus every disjoint pair of such five-sets costs at least
one more miss. These sites have a different number of
points in $A$ from all three profiles already counted.

For $022,031,032$ fix an edge $E$ in $H_2$ whose complement
in $S_2$ contains an edge. In $S_3$ fix a vertex $v$ avoided
by an edge and a subset $W$ avoiding $v$, with $S_3-W$
an edge containing $v$. This is possible since there are
two distinct edges. For $a\in A$ let $a'$ be the cyclic
successor in some order. Use the following pairs, one for
each $a,E$.

* At $022$ use $a+E+v+R$ and $a'+(S_2-E)+W$.
* At $031$ use $a+E+W+R$ and $a'+(S_2-E)+v$.
* At $032$ use $a+E+W$ and $a'+(S_2-E)+v$.

All have size five and meet the complement condition.
Each site is used only once, since the two sides differ in
their counts on $R$ or $S_2$. At $022$ the six edges give
18 further misses. At $031$ all edges work, since at most
two pairs are absent on the five points of $S_2$. At least
24 more misses result. At $032$ at most four pairs are
absent, so at most one complementary triple lacks an edge.
The three profiles count
$$
           f_2 f_3+12(10-f_2)+15(6-f_3)\ge120-6f_2.
$$
Adding $3(f_2-1)$ gives at least 90 for $f_2\le9$, and at
$f_2=10$ all ten edges work.

At $041$ partition the six points of $S_2$ into two triples
$U,V$ each containing an edge, in either fixed order. There
are at least six such partitions since at most seven absent
pairs span at most four triangles. In $S_3$ cyclically order
the $f_3\ge2$ vertices whose complement is an edge. For
each $a\in A$ and each such $v$ use the disjoint pair
$a+U+v,a'+V+v'$ with both cyclic successors. Again the
pairs use separate sites, giving at least $18 f_3$ extra
misses. The profiles already count
$$
              f_2 f_3+9(15-f_2)+18(3-f_3).
$$
For $f_3=3$ or $f_2\le12$ this suffices. Otherwise at most
two pairs in $S_2$ are absent and all ten partitions work,
giving 60 extra misses.

## One varying graph

Now $S_3$ is a fixed pair $P$. Put $Z=S_2\cup R$ of size
seven and $m=f_2$. Regard $H_2$ as a graph on $Z$ with
$r$ isolated vertices. The three profiles give
$$
                  m+6\left(21-\binom r2-m\right).               \tag{1}
$$
These are the complements within $Z$ of the edges and all
sets taking two points of $A$, one of $P$ and a nonedge
of $Z$ with at least one nonisolated endpoint.

For every partition $Z=T\sqcup U$ into a four-set and
a triple, each containing an edge, count the following
eleven sites.
$$
           T+a,\quad T+p,\quad U+a+p
               \qquad(a\in A,\ p\in P).
$$
The first two kinds can have only colors 1 and 3 respectively,
and the third cannot have color 2. Indeed an edge on the
other side gives a witness against color 2 in every case.
At $T+a$ the two other points of $A$, all of $P$ and a
nonisolated vertex in $U$ exclude color 3. At $T+p$ use
all of $A$, the other point of $P$ and such a vertex to
exclude color 1.

**At least two of the eleven sites are missed.** Otherwise
at least two $T+a$ and one $T+p$ survive. For the other
point $p'$ of $P$, every $U+a+p'$ is then missed, by taking
a different surviving $a'$ and the surviving $p$ to exclude
both remaining colors. This is impossible. The eleven-site
families are disjoint across the partitions and disjoint
from (1).

For $m\ge7$ write $21-m=\binom n2+k$, $0\le k<n$. By
Kruskal–Katona the number of usable partitions is at least
$$
       35-\binom n3-\binom n4-\binom k2-\binom k3.
$$
Here the subtractions count the possible independent triples
and four-sets. In rows $030,040,050$, adding twice this
bound to (1) gives minima $105,111,91$ respectively over
the indicated ranges. In row $020$ any graph of four or
more edges on four vertices has disjoint edges. Keeping
these on opposite sides gives at least six partitions
by choosing which edge is in the triple and adding one
of the three isolated vertices. This suffices since (1)
is at least 78.

## The two graphs on three vertices

For $010$ there is only a path or triangle on $S_2$.
Use just the forced sites in (1) and the three forced
color families described above. The [generator](pair_graph_322.py)
uses four indicators per five-set for a miss or one of the
three colors, requiring exactly one and excluding equal
nonzero colors on disjoint sets. For the path or triangle
take as edges the complements in $S_2$ of the first
$m=2,3$ vertices. Unit clauses specify all the forced
sites. With those removed from the remaining miss count,
allow respectively 9 or 14 further misses. These formulas
are unsatisfiable by CaDiCaL and the independent
[ordered RUP checker](square_rup.cpp).

| $m$ | Variables | Clauses | Verified inferences |
|---:|---:|---:|---:|
| 2 | 6154 | 40381 | 44661 |
| 3 | 6509 | 44082 | 90925 |

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B pair_graph_322.py --checker /tmp/square_rup
~~~

This excludes every nontrivial preserving component and
proves the assertion about neighbors.

## Transfer to the singleton theorem

Assume now that all exchanges to active misses from
$421,331$ use the singleton class. Apply the proof of
[the singleton theorem](Singleton-Exteriors.md#the-theorem)
with the following changes.

* Treat a $322$ as a component by itself, with every point
  fixed for preserving swaps. The description of all
  extensions of each opposite four-set $B$ holds by the
  equivalence proved above. In particular all 60 sites
  $B+x$ are missed. The crossing rule remains true. When
  two choices of representatives at a crossing differ in
  one point, the opposite active members are related by
  an exchange realized by a colored extension of the same
  four-set. Thus at a $322$ this exchange would have to be
  preserving. A crossing to $322$ still has just one
  opposite member, and a crossing from $322$ to $421,331$
  still has one member on the return row. The packing
  argument is unchanged since distinct large components
  still have distance at least two.
* Only same-class omissions are erased at $322,511$.
  In the [table proof](Isolated-Exteriors.md#an-erasure-with-incomplete-rows)
  with two erased rows of these types, both omissions
  therefore have equal endpoint colors in their respective
  rows. The exchanged points have the same missing color
  by their common split. If one column is blank at an
  endpoint-class exchange, that common color must also
  be the color of the two omitted points in both rows.
  This is exactly the condition used in the blank-column
  proof. If both columns are colored, the two same-class
  disagreements are zero. Nothing else in the matching
  charges changes.
* The only further adjustment is in the
  [ordinary reserve](Singleton-Exteriors.md#the-ordinary-reserve)
  when the chosen root $C$ has type $322$. Among its
  missed exchanges there may now be $w$ active ones of
  type $511$. The lower bound on $n_0$ decreases by $w$,
  costing $405w$. These $511$ sites each retain at least
  1836 after all charges to $331$. They meet the root in
  four points, so are distinct from its $511$ crossing
  partners used in the same count. They cover this cost
  in full.

Hence the contradiction to the positive required excess
still holds. This proves the stated bound of 90.
