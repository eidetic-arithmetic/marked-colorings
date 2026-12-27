# Two disjoint triples at twelve points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The sharp loss

Take three intersecting families of five-sets on twelve points, called
green, red and blue. Suppose there are disjoint triples $I,J$ such that

* every green set meets $I$, and for each four-set outside $I$ at most
  one of its three extensions into $I$ is green,
* red has the same properties with $J$.

Then at least **90** five-sets are uncovered. This holds even when
we count only the 660 sites specified below. The third family is
arbitrary subject to intersection. These are unmarked sites.
The proof uses [two finite local checks](two_triples.cpp).

For example, a green transversal pair $a,b$ suffices for the first
condition if the four-sets with both extensions green have a common
point $x$. Use $I=\{a,b,x\}$. This needs only one common point
for each of the two colors. See also the [one-color result with two
common points](Weighted-Outer.md#a-pair-inside-the-doubles-suffices).

For sharpness take strict majorities on $I,J$ and on five of the six
remaining points. An uncovered set consists of the spare point, one
point of each triple and two of the five, giving $3^2\binom52=90$
uncovered sets [as in the one-majority case](Projecting-Triples.md#ninety-losses-at-twelve-points).

## The 660 sites

Keep just one label at each covered site. Write $V$ for the six
points outside $I,J$ and use $i\in I,j\in J$. For each triple
$P\subset V$ take the nine matrix entries and the six terminals
$$
 X_P(i,j)=P+i+j,\qquad P+(I\setminus\{i\}),\qquad
 P+(J\setminus\{j\}).
$$
Combine complementary triples into ten unordered splits $\sigma$.
Write $l_\sigma$ for the number of blanks on the 30 sites of a split.

For each pair $Q\subset V$ take a block of 24 sites
$$
\begin{aligned}
 U_{ij}&=Q+(I\setminus\{i\})+j,&
 W_{ij}&=Q+i+(J\setminus\{j\}),\\
 s_i&=(V\setminus Q)+i,& t_j&=(V\setminus Q)+j .
\end{aligned}
$$
Write $a_Q$ for its number of blanks and $b_Q$ for its number of
blue entries among $U,W$ alone. All sites just listed are distinct.
The desired inequality is
$$
               \sum_\sigma (9-l_\sigma)\le\sum_Q a_Q.
$$

## Local bounds

For each split we can choose $d\ge 9-l_\sigma$ and a lower bound
on the block cost $a_Q$ for **every** edge $Q$ of each triangle
$P,V\setminus P$. Denote the two lower bounds in increasing order
by $p\le q$. A cap on the low triangle means $b_Q\le3$ on
all three of its edges. The following choices are possible.

| $d$ | Required bounds | Additional conclusion |
|---|---|---|
| $0$ through $3$ | $d\le q+[p\ge2]$ | |
| $4$ | $p\ge2,\ q\ge3$ or $p<2,\ q\ge4$ | cap if $p<2$ |
| $5$ | $q\ge4$ | cap if $p<4$ |
| $6$ | $p<2,\ q\ge4$ | cap |

When $d=5$ and $p<2$, mark the high triangle with weight one.
When $d=6$, mark the high triangle with weight two.
Call an edge **cheap** if it belongs to a marked triangle of weight
$w$ and $a_Q<4+w$ for that mark. We can make the choices so that

1. every cheap edge has $b_Q>3$,
2. any two cheap edges intersect, even across different splits.

In particular the triangle opposite any mark contains no cheap edge.

### Matrix and terminal check

Here are the details for reproducing the table. Use one bit per
color and zero for a blank. A matrix admits at most one green per
column and one red per row by the four-set hypotheses. Across the
two matrices, equal nonzero entries with different row **and**
different column are forbidden by disjointness. In the code,
`generate` lists matrices and accumulates the forbidden bits.

The terminal omitting $i$ from $I$ can use green or blue, except
for colors used anywhere on row $i$ of the opposite matrix.
The terminal omitting $j$ from $J$ can use red or blue, except
for colors on opposite column $j$. Start $d$ at nine minus the
matrix blanks and the terminals with empty palette. If this
is nonpositive, take $d=p=q=0$.

For edges $Q$ of a triangle use the matrix $x$ on its **opposite**
triple and any retained terminal colors on that same opposite
triple. For $U_{ij}$ delete the colors of

* $x(i,h)$ for $h\ne j$ and the terminal omitting $j$ from $J$,
* $s_i$ and $t_h$ for $h\ne j$.

For $W_{ij}$ interchange $I,J$, transposing the matrix.
These deletions all follow from disjointness. The number of
positions among $U,W$ still allowing blue after the matrix
deletions alone bounds $b_Q$ from above.

Enumerate $s$ in blank, green, blue with at most one green and
$t$ in blank, red, blue with at most one red. Count their blanks.
For each row of $U$ count the positions allowing neither green
nor blue, subtracting one if any of them allow red. Indeed at
most one position in that row can be red by the four-set hypothesis
for $J$. Likewise count the positions allowing neither red nor
blue in each column of $W$, subtracting one if any of them allow
green. Minimize this total over $s,t$ to obtain a valid lower
bound for every edge in the triangle (`Block::minimum`).

First ignore all terminal colors in the block bounds. If the table
holds and no mark is called for, keep these bounds. Otherwise
`options` refines the choices. A terminal allowing blue may still be
ignored with no cost. At each nonempty palette excluding blue,
either charge a blank by decreasing $d$ by one or retain its sole
possible color in the block calculation. The actual coloring
determines a branch. Stop with zeros if $d$ reaches zero. Every
positive branch satisfies the table, and `check_local` records the
matrix and retained terminal colors giving the high bound whenever
a mark is called for.

### Two cheap edges

For each recorded template use every choice of $s,t$ again.
Count their blanks and all empty palettes of $U,W$, obtaining
$h$. Let $u,v$ be the sets of positions in $U,W$ respectively
allowing only blue. At a cheap edge $h<d=4+w$ and we have room
for at most $r=d-1-h$ blanks in $u,v$ together. The program
checks
$$
 |u|+|v|-r>3,\qquad
 |u\cap v'|+|v\cap u'|>r+r'
$$
for every such pattern and every pair of patterns, including
repetitions. It retains all label orders. If $Q,Q'$ are disjoint,
$U_{ij}(Q)$ and $W_{ij}(Q')$ are disjoint for each $i,j$,
and so are $W_{ij}(Q)$ and $U_{ij}(Q')$. Each counted conflict
therefore needs its own blank. The second inequality rules this
out, proving the two claims about cheap edges.

Run the following commands here with assertions enabled.

```sh
g++ -O3 -std=c++17 -Wall two_triples.cpp -o /tmp/two_triples
leancap-run /tmp/two_triples
```

```text
83551 matrices, 4217142 ordered pairs, 4824 refined, 264108 positive refinements
1686 and 156 marked templates, 4581 cheap patterns
```

## Counting complementary triangles

For a graph of $e$ edges on six vertices, let $k$ be the number
of splits with at least one triangle in the graph and $m$ the
number with both. Then
$$
                  e-k\ge m/2 .
$$
If $k>0$, also $e-k\ge2$ except for $K_5$ with an isolated
vertex or with a leaf.

Indeed there are $k+m$ triangles. For $3\le e\le9$ their
Kruskal–Katona upper bounds are $1,1,2,4,4,5,7$ respectively,
at most $e-2$. For $e=10,11$ remove a vertex of minimum
degree $j\le3$, losing at most $\binom j2$ triangles. For
$j=2,3$ the preceding bounds again give at most $e-2$ in total.
For $j=0,1$ we get at most seven or one of the two exceptions,
both having $k=10,m=0$. Finally for $e=12,13,14,15$ the
Kruskal–Katona bounds are $11,13,16,20$, each at most $2e-10$.
Use $k\le10$ to finish.

For each positive integer $t$ let $E_t$ consist of the edges
with $a_Q\ge t$, and use subscripts $t$ for the graph counts.
On a split put
$$
 B_\sigma=\sum_{t=1}^4[\text{at least one triangle in }E_t]
               +[\text{both triangles in }E_2].
$$
Then
$$
 \sum_\sigma B_\sigma=\sum_{t=1}^4 k_t+m_2
       \le \sum_{t=1}^4 e_t-(e_4-k_4),
$$
since $(m_1+m_2)/2\ge m_2$. The local table gives
$d\le B_\sigma+w_\sigma$ with zero weight for an unmarked split.

Write $E=E_4$ and let $C\subset E$ consist of the cheap edges.
Let $b_*$ count splits with exactly one triangle in $E$ and a
$C$-edge on its opposite side. Each saves a unit in the last
bound. Indeed, write $a$ for the minimum cost on the opposite
side. Here $a<4$ and $B_\sigma=4+[a\ge2]$. If $a<2$ and
$d\ge4$, the table forces the $q$ side to be the unique
$E$-triangle and caps its opposite. The same holds if $2\le a<4$
and $d\ge5$. Both contradict $b_Q>3$ on the cheap edge.
Thus $d\le B_\sigma-1$ on these splits.

## Paying for the marks

For $r=1,2$ let $\mathcal T_r$ consist of the marked triangles
of weight at least $r$. Every edge of their two-element shadow
$\partial\mathcal T_r$ outside $C$ belongs to $E_{4+r}$. We show
$$
 \sum_{r=1}^2\bigl(|\mathcal T_r|-
                  |\partial\mathcal T_r\setminus C|\bigr)
                 \le e_4-k_4+b_* .
$$

Fix one of the two families $\mathcal T_r$. It has size at most
ten and each of its triples meets every edge of $C$. We bound
the difference in parentheses by one.

* For $C$ empty or a singleton use Kruskal–Katona. For one
  through ten triples the minimum shadow sizes are
  $3,5,6,6,8,9,9,10,10,10$. In particular there is no positive
  difference for empty $C$, or for a singleton with at most
  nine triples.
* If $C$ is a star with center $v$ and at least two leaves,
  assign to each triple $vxy$ its pair $xy$. Every remaining
  triple contains all leaves. For at least three leaves there is
  at most one such triple. For two leaves $a,b$ assign to each
  remaining $abx$ the edge $vx$ if $vax$ or $vbx$ belongs to $\mathcal T_r$
  and $ax$ otherwise. These are distinct shadow edges outside
  $C$ unused by the first assignments.
* The only remaining pairwise intersecting $C$ is a triangle.
  Each triple uses at least two of its vertices. Orient $C$
  cyclically and assign each $abx$ with $a\to b$ and $x$
  outside the triangle to $ax$. Only the triangle itself may
  remain.

This proves the desired sum bound when $e_4-k_4\ge2$, and
when $k_4=0$ there are no marks. In either exceptional graph
every edge of $C$ within the five-clique gives a distinct split
counted by $b_*$, using the other three clique points as the
unique triangle. A leaf edge in $C$ gives four such splits.
Thus $b_*\ge2$ suffices except possibly for empty $C$ or a
single clique edge. In the latter case at most nine triangles
meet that edge, so neither case has positive difference.

Finally $\sum_\sigma w_\sigma=|\mathcal T_1|+|\mathcal T_2|$.
Combining the bounds gives
$$
 \sum_\sigma(9-l_\sigma)
 \le \sum_\sigma B_\sigma+\sum_\sigma w_\sigma-b_*
 \le \sum_{t=1}^6 e_t \le \sum_Q a_Q .
$$
This proves the sharp loss.
