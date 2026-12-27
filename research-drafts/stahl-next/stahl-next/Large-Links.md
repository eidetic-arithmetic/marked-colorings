# Large components with one varying point

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Result

Use [the exterior hypothesis](Effective-Links.md#a-list-theorem-without-a-swap-condition)
at active misses in a partial proper three-coloring of five-sets
on twelve points. There is **no swap hypothesis**. Assume at
most 89 misses. Join active sites by effective exchanges, so
the two sites have states with a common opposite four-set
and differ in just one point.

Suppose a connected component has four common points and
$n\ge5$ members. Then **$n=5$ or $6$, all members have
type $511$ with at most one exception, and an exception
must have type $421$ and occur at $n=5$.**

Consequently every such component has an average saving of
at least 1934 per member in the
[matching accounting](Isolated-Exteriors.md#the-prices),
using only the same-class erasures, the direct choices at
$511$ and the usual reversals at $421$. Indeed
$(4\cdot3086-2674)/5=1934$.

## Enumerating the local colorings

Write $A$ for the common four-set, $W$ for the other
eight points, $Z$ for the set of $n$ active extensions in
the component and $S_1,S_2,S_3$ for its external classes
in the [list theorem](Effective-Links.md#a-list-theorem-without-a-swap-condition).
For $t\in Z$ let $P_t$ be the vector of exterior class sizes
at $A+t$. Write $s=(|S_1|,|S_2|,|S_3|)$, $p=\prod_i s_i$
and $p_t=\prod_i P_{t,i}$.

Here is the search in [large_links.py](large_links.py).

1. Use every nonincreasing $s$ of sum $8-n$. Sort the vertices
   of $Z$ by $P_t$, each vector a permutation of one of
   $511,421,331,322$ and coordinatewise at least $s$.
   By [the state count](Effective-Links.md#one-varying-point)
   require $\sum_t p_t+np$ even and
   $$
                 m=n+2\sum_t p_t+(2n+1)p\le89 .
   $$
   Each unchosen profile adds at least five to $\sum p_t$.
2. Color the pairs of $Z$ in lexicographic order. The
   numbers of incident pairs of the three colors at $t$
   must be exactly $P_t-s$. Reject rainbow triangles.
   For an edge $tu$ of color $i$, it is effective precisely
   when for each other color $j$ either $s_j>0$ or a point
   of $Z$ is joined to both $t,u$ in color $j$. Require
   connectedness by the effective edges.
3. Minimize the word consisting of the sorted profiles
   followed by the pair colors, under permutations of
   the three colors preserving $s$ and permutations of
   the vertices of $Z$. After each renaming sort the
   profiles again and try all orders on the ties.

The cases with $m<69$ give just the four rows below.
Use colors $1,2,3$ for these descriptions. The vectors
in the third column give multiplicities of profiles.

| $n$ | $s$ | Profiles | Pair colors |
|---:|---|---|---|
| 6 | $110$ | six $115$ | all 3 |
| 6 | $110$ | one $115$, five $151$ | 3 at the first vertex, 2 elsewhere |
| 5 | $111$ | five $115$ | all 3 |
| 5 | $210$ | one $214$, four $511$ | 3 at the first vertex, 1 elsewhere |

The computation checks the assertion on the types
directly on these rows.

## The remaining test

For $m\ge69$ require a partial proper coloring, representing
a site by exactly one of a miss and the three colors.
Use every state at every $C=A+t$ in the component. Prescribe
the three colors at its opposite $B$ and the miss at $C$.
For $y\in A$, $B+y$ is missed, since otherwise an effective
exchange would remove a common point. Also prescribe a
miss at $B+t$ when the representatives are external. These
are $m$ distinct forced misses by the list theorem. Bound
the number of further misses by $89-m$.

At each forced opposite miss use the
[activity test](Triple-Exterior-Cases.md#proof). A rainbow
triangle forces activity, and at an active site the exterior
assignment avoids the incident labels and requires a label
on every pair of distinct assignments. The exterior color
of each of the original representatives is forced by its
colored extension of $B$. Even without activity the incident
labels avoid this color, so any fully labeled triangle on
points with prescribed colors $1,2,3$ forces activity.

For $y\in A$ and $v$ in a class of size at most two at $C$,
forbid activity at $C-y+v$. Indeed an effective exchange
is impossible. If only one nonswap color has a common
representative across the exchange, the
[loss argument](Effective-Links.md#proof) gives an effective
exchange removing $y$, also impossible. But supports
without a common representative are disjoint and would
need at least $5+2$ of the six available positions.

Finally order a word of activity indicators at the opposite
misses followed by miss indicators at all $C-y+v$ for
$y\in A,v\notin C$. Use [lexicographic comparisons](Triple-Exterior-Cases.md#proof)
against every single transposition preserving $A$, $Z$
and the table of exterior colors at $A+t$ for $t\in Z$.
Each such permutation preserves the whole test before the
comparisons, so a minimum word on an orbit meets them all.

## Replay

Use CaDiCaL and the independent ordered RUP checker
[square_rup.cpp](square_rup.cpp).

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B large_links.py --checker /tmp/square_rup
~~~

| $n$ | Shapes after the local count | Contradictions | Verified inferences |
|---:|---:|---:|---:|
| 8 | 0 | 0 | 0 |
| 7 | 1 | 1 | 5562 |
| 6 | 13 | 11 | 222142 |
| 5 | 33 | 31 | 603002 |
