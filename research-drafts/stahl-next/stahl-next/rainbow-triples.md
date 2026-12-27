# The five singleton runs outside a rainbow pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a least-order saving at order 26 with arbitrary weights
supported on five points, take any [rainbow pair with ordered
exceptions](rainbow-exceptions.md#the-two-four-sets). Start with
any mark, then take each outside point in order if its exception
misses all points taken so far. **Exactly three outside points**
are taken, for every starting mark. Use the actual traces of the
exceptions on the marks and outside points for these runs.

We also give two restrictions at any order. The [sites with one
mark](#a-bipartite-graph-of-sites) on the outside points using
only the common palette have a bipartite disjointness graph.
After taking one such site, a [connected graph on the four
remaining marks](#complementary-marked-pairs) prevents disjoint
triples from taking complementary marked pairs.

## Notation

Use the [ordered graph](rainbow-greedy.md#two-fours-and-a-triple)
on five initial marks $T$ and the outside ordinary points $R$.
It has no independent ordinary five-set. The common palette $P$
of size $W+4$ suffices at every independent five-set and on all
sites in $X\cup T$ or $B\cup T$. More generally, on sites in
$Y\cup R\cup T$, for $Y=X$ or $B$, only the indexed names $c_v$
can occur besides $P$. Such a name requires both its index $v$
and a point of $E_v$. Each $E_v$ meets both sides $X,B$.

Trim all palettes to exact demand and identify them with indicator
vectors when adding or subtracting. Write $X_i,B_i$ for the
palettes on $X+i,B+i$.

## A bipartite graph of sites

Use all sites $F+i$ with $F$ an ordinary four-set in $R$ and
$i$ a mark, whose palettes are contained in $P$. Join disjoint
sites. On a walk of two edges, with palettes $U,V,Z$ and marks
$i,j,k$ in order,
$$
                   U-X_i=Z-X_k,\qquad U-B_i=Z-B_k.          \tag{1}
$$
Indeed let $D$ be any triple in $B$. If $i\ne k$, use the palette
$M$ at $D$ with the two marks off $i,j,k$. The four disjoint
sites with palettes $U,V,X_k,M$ exhaust $P$, as do the ones with
$Z,V,X_i,M$. If $i=k$ choose an arbitrary third mark in place
of $k$ in the first exhaustion and use it again in the second.
Interchange sides for the other identity.

On an odd cycle both differences are constant over all vertices.
A positive entry would put the same name on adjacent sites, and
the entries sum to zero. Thus every site there has palette
$X_i=B_i$ at its mark. There are at least three marks on the
cycle. Take an edge and another cycle mark $k$ different from
both edge marks. Take the edge palettes and $X_a,B_b$ at the two
remaining marks. These are pairwise disjoint and exclude the
common palette $X_k=B_k$, requiring $W+5$ names. This proves
bipartiteness.

## Complementary marked pairs

Fix one outside site $F+i$ as above. Work on $S=R\setminus F$
and the four marks $T'=T-i$, of total weight $W'$. Removing
the palette at $F+i$ leaves $P'$ of size $W'+3$. Use any triples
$D\subseteq S$ and pairs $ab\subseteq T'$ such that $D+a+b$
uses only $P'$. Put the edge $cd=T'\setminus\{a,b\}$ in a graph
on the four marks for each such choice. With $M$ the palette at
that site, we have
$$
               M+X_c+B_d=M+X_d+B_c=P'
$$
by disjointness and the sizes. Thus $X_c-B_c=X_d-B_d$.

If the graph is connected there cannot be disjoint triples taking
complementary pairs. In fact the common difference gives
$$
               X_c=U_c\sqcup A,\qquad B_c=U_c\sqcup H
$$
with $A,H$ disjoint of the same size $s$ and $U_c=X_c\cap B_c$.
The $U_c$ are pairwise disjoint, also disjoint from $A,H$.
There must be $s\ge1$ since otherwise the four $U_c$ use $W'+4$
names. The union of the eight palettes has size $W'+4-2s$.
All $2s-1$ other names belong to **every** $M$ above, proving the
claim. In particular a single triple taking every marked pair
suffices for connectivity.

## One run of four

Now take $|R|=13$. Each singleton run takes at most four ordinary
points. If it takes at most two, at least eleven remain with at
most two predecessors each on the remaining four marks and ordinary
points. This is impossible by the [eleven-vertex argument](rainbow-greedy.md#eleven-vertices-with-two-predecessors).
Indeed on eleven of them any extension of a pair and two singleton
labels must have sizes four, four and three with the pair on a
four, by [the same two exclusions](rainbow-greedy.md#two-fours-and-a-triple).
The forest argument then applies after just one singleton choice.

Suppose instead that the run at $i$ takes four points $F$. We
can use the preceding restriction on $S$, now of size nine.
Each point of $S$ has a predecessor in $F+i$. On $S\cup T'$
there are at most two predecessors per ordinary point. Complete
each list to two by adding marks of $T'$ as needed. Call the
number of marks in this list its cost, so the cost is two minus
the number of ordinary predecessors in $S$.

### The cycle excluding a cheap four

For an independent four-set $Q$ of $S$ the cost sum cannot be at
most three. This sum bounds
$$
 \sum_{v\in Q} \bigl(|E_v\cap T'|+|E_v\cap X|-1+|E_v\cap B|-1\bigr).
                                                               \tag{2}
$$
Indeed reserve one place of $E_v$ for $F+i$ and one for each
side. The ordinary predecessors in $S$ use distinct further
places. Padding with marks after removing $F+i$ does not change
their number. This is why the first run uses the actual traces.

Choose one side $Y$ and omit one mark $a\in T'$ so that on
$G=Q\cup Y\cup(T'\setminus\{a\})$ the edges joining each $v\in Q$
to $E_v\cap G$ form a linear forest.

* If at most one mark incidence occurs in (2), omit its mark if
  present and choose the side with at most one extra incidence.
  The [independent-set inequalities](rainbow-exceptions.md#independent-points-and-the-equality-case)
  give a perfect matching by Hall's theorem. There is at most
  one further edge.
* Otherwise one side has just a matching. Every $v$ has at most
  two marks in $T'$ in its exception. If some $v$ has two, omit
  one of them. Otherwise omit any occurring mark. The at most
  two remaining mark edges touch distinct points of $Q$, again
  giving a linear forest.

Complete the forest to a cyclic order of the eleven points.
The eleven stable five-sets use only $P'$. Indeed the indexed
names are excluded by the prescribed edges. The opposite side
with $a$ takes another $1+w_a$ names away. These stable sets
form an odd cycle under disjointness, and each point occurs
five times. With $W'-w_a+2$ names the capacity is at most
$5(W'-w_a)+10$, one short of demand.

### A triple taking every pair

Repeatedly choose the latest remaining ordinary point of $S$ and
remove it and its remaining predecessors. The chosen set is independent
and each step removes at most three points. If we get four points,
the other five were counted among their predecessors, giving total
cost at most $8-5=3$, impossible. We therefore get three, each with
two ordinary predecessors. This triple is independent even together
with all four remaining marks. It gives the connectivity needed in
the [complementary-pair argument](#complementary-marked-pairs).

### Reordering after deletion

There is a stronger test for **any** outside site $F+i$ using only
$P$. At any nine points $S$ of $R\setminus F$ use the original
undirected edges and let $h_v$ be the summand in (2). Some
nonempty $D\subseteq S$ satisfies
$$
                 \deg_D(v)+h_v\ge3\quad\text{for all } v\in D.
$$
Otherwise repeatedly remove a vertex with sum at most two and
put it last among the remaining vertices. In this new order
each vertex has at most $2-h_v$ earlier ordinary neighbors.
Keep all its actual mark neighbors in $T'$ and fill with marks to
two predecessors. Its cost is at least $h_v$. The cycle test
needs only (2), the original ordinary adjacencies and the actual
mark traces, so the same nine-vertex contradiction applies.
In particular, a first run of four would fail this test with
the original order.

## Replay on nine vertices

The [enumeration](rainbow_triples.cpp) excludes the resulting
graph. There are four initial marks and nine ordinary vertices
with two predecessors each. We require no independent ordinary
five, no independent ordinary four of cost at most three, and
no two disjoint independent ordinary triples taking complementary
pairs of marks. Taking a pair means that the triple and the pair
together are independent.

```sh
leancap-run bash -c 'g++ -O3 -std=c++17 rainbow_triples.cpp -o /tmp/rainbow_triples && /tmp/rainbow_triples'
```

As in the [eleven-point check](rainbow-greedy.md#replay), sort
the predecessor pairs by larger and then smaller index, allowing
repetitions, and rename the first two marks. Keep the independent
pairs, triples and fours already seen. To extend by a vertex it
suffices to test whether its ordinary predecessors hit the set.
Track the union of the marked predecessors separately from their
total cost. For a new triple try all six splits with each earlier
disjoint triple. Both new triples would share the new vertex, so
there is no need to compare them to each other. The numbers of
prefixes entered from size zero through nine are

```text
1 1 10 105 1275 17864 265979 2810197 7306207 0
```

This proves the result.
