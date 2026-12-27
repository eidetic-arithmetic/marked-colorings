# Average the palettes before choosing a matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A joint bound in all ranks

Properly color some $r$-sets of $2r+2$ points with three
colors, $r\ge1$. Let $L$ count the missed sites. At every
$(r+1)$-set $X$ take the colors of the covered sites in $X$.
Enlarge these lists to palettes $P(X)$ with
$P(X^c)=\{1,2,3\}\setminus P(X)$. This is possible since
the two lists are disjoint. Choose this enlargement **once on
the entire middle layer**.

For a uniform perfect matching $M$, take its cube of choices
of one end of every pair. Write

* $m$ for the number of actual misses on its edges,
* $c$ for the number of edges whose endpoint palettes are
  disjoint, necessarily missed,
* $e$ for the number of vertices with empty palette.

Put $t=r+2$, $b=\lfloor(t-1)/3\rfloor$. Write $F(t)$ for the
minimum of $\sum_{i=1}^3\binom{a_i}2$ over nonnegative integer
triples of sum $t$. It is attained at sizes differing by at
most one. Then
$$
 \mathbb E(c-be)\le
       \left(1-\frac{F(t)}{\binom t2}\right)\mathbb E m,\qquad
 \mathbb E m=\frac{(r+1)2^r}{\binom{2r+2}r}L .                 \tag{1}
$$
Consequently one matching beats or meets the resulting
average for **any prescribed linear combination**
$c-be+\lambda m$. The distinction between $c$ and $m$ matters
when using [witnesses on the cube](Cube-Extension.md#packing-forced-losses-among-the-600-other-sites).
A one-color intersection on an edge can still be missed.

For the proof condition on retaining a missed site $S$.
Of the $t$ extensions by one point, the two endpoints are
a uniform pair by symmetry on the complement of $S$.
If $z$ of the extensions have empty palette, select one
color in each of the others. At least
$$
                         F(t-z)\ge F(t)-bz
$$
pairs have a common color, since $F(j)-F(j-1)=\lfloor(j-1)/3\rfloor$.
This bounds the conditional probability of a forced miss.
Summing the corrections uses the identity
$$
  \sum_{S\text{ missed}}\Pr(M\text{ retains }S)
                   \frac{z(S)}{\binom t2}=\mathbb E e .
$$
Indeed count the incidences of empty vertices with edges.
Each such vertex contributes $r+1$ missed edges, and each
retained miss contributes $2z(S)/t$ incidences in conditional
expectation. Since $t-1=r+1$ this is exactly the identity.
This proves (1).

For equality choose positive balanced sizes $a_i$ summing to
$t$. Use disjoint blocks of sizes $2a_i-1$ and a spare point.
Cover by the strict majorities on the three blocks, keeping
one available color per site. Take the full majority palettes
on the middle layer. All vertices have a majority since
$\sum_i(a_i-1)=r-1$. A missed site uses the spare and exactly
$a_i-1$ points in each block. Its extensions have singleton
palettes with multiplicities $a_1,a_2,a_3$, so the conditional
count is exact on every miss.

## The consequence at twelve points

Here $F(7)=5$ and $b=2$. On every cube
$$
                               c-2e\ge10 .                     \tag{2}
$$
Without empty palettes this follows by filling the nonempty
edge intersections and applying the [hexagon bound](hexagon.md#theorem).
With one to three empty vertices replace one empty palette
by a singleton and its opposite by the complementary doubleton.
For each neighbor the sum of the gains over the three choices
is zero for an empty neighbor, one for a singleton or doubleton
and three for a full palette. At least four neighbors are
nonempty, so some choice reduces $c$ by at least two.
Repeat. If $4\le e\le9$, the edges incident to empty vertices
number at least $6e-\lfloor e^2/4\rfloor$ by bipartiteness.
For $e\ge10$ they number at least $3e$. Both estimates give (2).

**Suppose $L\le76$.** Minimize $m$ and, among its minimizers,
choose the least $c-2e$. Then either $m\le17$, or
$$
                m=18,\qquad c\le17\ \text{or}\ e>0 .          \tag{3}
$$
Indeed if $m\ge18$ for all matchings, (1) gives some matching with
$$
             8m+c-2e\le
             \left(8+\tfrac{16}{21}\right)\frac{8\cdot76}{33}
             =\frac{111872}{693}<162 .
$$
By (2) this matching has $m=18$, and then $c-2e\le17$.
The tie rule preserves the conclusion. In particular, among
the charge-18 assignments only those with empty palettes
need to be tested. This selection uses actual misses on the
minimizing cube, so the comparison with any second matching
continues to hold.
