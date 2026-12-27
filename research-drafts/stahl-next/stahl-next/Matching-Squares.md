# What remains of the switching class on a perfect matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## An exact projection

Take the $k$-sets on $2k+2$ points, $k\ge2$, and put $n=k+1$.
Let $\mathcal F$ be a family of sites. Suppose the disjoint
graph $R$ has both endpoints of every edge in $\mathcal F$,
has odd interlacing parity and satisfies $PRP^{\mathsf T}=0$
over $\mathbb F_2$ with $P$ the incidence of $(k-1)$-faces.
**There is no replacement, privacy or coloring hypothesis.**

Choose any perfect matching. The cube $Q_n$ consists of the
transversals of the pairs. Write $Bx=-x$ for antipodal reversal,
$x^i$ for reversal in direction $i$, $D_i f(x)=f(x)+f(x^i)$,
and $Bf(x)=f(-x)$. A retained site uses at most one point per
pair. Identify it with the edge $C_i(x)$ between the two
transversals extending it. Mark the edges belonging to $\mathcal F$.

There are edge bits $f_i(x)=f_i(x^i)$ and constants $\delta_i$
of odd sum such that
$$
 r_i=f_i+Bf_i+\delta_i,\qquad a_{ij}=D_j f_i+D_i Bf_j\quad(i\ne j)
$$
have these properties.

1. If $r_i(x)=1$, the edge $C_i(x)$ and its antipode are marked.
2. If $a_{ij}(x)=1$, some $i$-edge in the $i,j$ square at $x$
   and some $j$-edge in the opposite square are marked.

Conversely, these tests are **exact on the matching**. They
suffice for the existence of an odd graph in the kernel whose
edges *between two retained sites* satisfy the support requirement.
Edges using other sites are unrestricted in this converse.
The choices of incidence bits on different matchings would still
have to be made compatible for a global converse.

### Proof

Use the [switching formula](Interlace-Switches.md#a-formula-in-complementary-middle-layers)
with incidence bits $z_{C,p}$ and $w(S)=[p_*\in S]$ for one fixed
point $p_*$. Let $\delta_i$ indicate its pair. Set $f_i(x)$
equal to the sum of the two incidence bits at $C_i(x)$ for
the two points of pair $i$. The first equation gives exactly
the entry of $R$ between the two opposite $i$-edges.

For the second, take the two parallel $i$-edges of the indicated
square as rows and the two parallel $j$-edges of its opposite
as columns. All four pairs are disjoint. Their unused pair
consists of the point in pair $j$ omitted by the row and the
point in pair $i$ omitted by the column. Summing the four entries,
the contribution of $w$ vanishes since the fixed point occurs
an even number of times among the unused points. The incidence
at the point omitted by a row in pair $j$ is counted twice for
that row. Similarly for a column in pair $i$. What survives
is the sum of the four edge bits, precisely $a_{ij}(x)$.

These tables and the opposite parallel pairs exhaust disjoint
pairs of retained sites. In each table the twice-counted bits
are free row and column toggles. None is used in any other table
apart from transposition, since the site and the additional pair
determine the square. None is used to set an edge bit. Row and
column toggles generate all even tables. We may therefore leave
each table empty for even parity and place a sole one at a marked
row and a marked column for odd parity. Extend the remaining
incidences arbitrarily and use the switching formula.

For the converse with arbitrary odd $\delta$, we may first
move to a single chosen coordinate. If a vector $d$ has even
sum then the linear bit $\ell(x)=\sum_i d_i x_i$ in $0,1$
coordinates satisfies $B\ell=\ell$. Choose a bit $p$ with
$p+Bp=\ell$ by taking one value freely on each opposite pair.
Adding $D_i p$ to $f_i$ and $d_i$ to $\delta_i$ preserves all
$r_i,a_{ij}$, since $D_iD_j\ell=0$. This also permits an
arbitrary further gradient with $Bp=p$.

## Curl and removing a flag

Set $g_i=Bf_i$ and write $c_{ij}=D_j g_i+D_i g_j$. This is the
ordinary square sum of the edge bits $g$. The opposite-pair bit
is still $r_i=g_i+Bg_i+\delta_i$. **Given the first support
test, the second is equivalent to requiring a mark in each
direction on every square where $c_{ij}=1$.** Indeed
$$
                      c_{ij}=a_{ij}+D_jr_i .
$$
If both parallel $i$-edges on a square are unmarked, the last
term vanishes. Thus requiring $a_{ij}=0$ there is equivalent
to requiring $c_{ij}=0$. The other half of the second test
is the first half for $a_{ji}$ at the antipode. In particular
for fixed $g,\delta$ the cost is additive across directions.
In each direction take the mandatory opposite pairs and a
minimum vertex cover of the remaining changing squares viewed
as edges of the $(n-1)$-cube. Those graphs are bipartite.

Among solutions with fewest marks, minimize the number of
opposite-pair flags. For every $i$-edge with $r_i=1$, **some**
incident $i,j$ square has both its $j$-edges unmarked.
Otherwise flip $g_i$ just on this edge. This removes its
opposite-pair flag. The only affected square sums have a
marked $i$-edge and a marked $j$-edge whether or not the
sum is one. This contradicts minimality. Apply this argument
separately to both antipodal edges. Also every mark must
serve its pair bit or a nonzero $a_{ij}$ in an incident
square, since otherwise it can be erased.

## An odd sum for every corner and order

Choose any ordering $\prec$ of the axes. Write $x^{(i,j)}$
for the result of flipping all axes strictly between $i$ and
$j$ in this ordering. At **every** corner $x$,
$$
             \sum_i r_i(x)+
             \sum_{i\prec j} a_{ji}(x^{(i,j)})=1.             \tag{1}
$$
Indeed for a fixed $j$, the terms $D_i f_j$ with $i\prec j$
telescope to $f_j(x)+f_j(x^{<j})$. The terms $D_i Bf_j$
with $i\succ j$ telescope to $f_j(-x)+f_j((-x)^{>j})$.
The two inner endpoints agree except in coordinate $j$ and
give the same edge bit. The remaining bits cancel with the
$r_j$ terms, leaving $\sum_j\delta_j=1$.

The operation here comes from OpenAI's
[VariableWL wrapping proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Combinatorics/VariableWL/Wrapping.lean)
at `row_parity_next`, `covers_rows` and `blocks_card_ge`.
We want every translated row hit by an obstruction. In this
setting the row is an ordered path of flips and the parity
comes from telescoping. One marked cube edge can pay for several
orders and several corners. The count of covered rows on its
own loses this multiplicity.

Let $b_n$ denote the least number of marks in the two tests.
Marking one full direction with the corresponding $\delta_i=1$
and $f=0$ gives $b_n\le2^{n-1}$. The natural question is equality
in every dimension. A lower bound gives immediately
$$
 |\mathcal F|\ \ge\
 \left\lceil\frac{\binom{2n}{n-1}}{n2^{n-1}}\,b_n\right\rceil
$$
by averaging over the matching. The [curl projection](Curl-Projection.md#the-unconditional-graph-bound)
proves $b_6\ge23$, giving $|\mathcal F|\ge95$. For partial three-colorings
there is a separate issue of [simultaneously solving the
equations at colored sites](Interlace-Switches.md#a-simultaneous-test-with-no-private-face-or-six-set-hypotheses).
The projection assumes an odd graph already exists on the misses.

## The boundary of the opposite pairs

For fixed $i$ identify opposite $i$-edges, giving the folded
$(n-1)$-cube. Let $R_i$ be the vertices of this quotient with
$r_i=1$. For $n\ge4$, counting ordinary boundary edges in this
quotient, the total number $m$ of marks satisfies
$$
                 2|R_i|+|\partial R_i|\le m.                   \tag{2}
$$
Indeed
$$
 a_{ij}(x)+a_{ji}(x)=D_jr_i(x)+D_ir_j(x),\qquad
 a_{ij}(x)=a_{ji}(-x).
$$
If $D_jr_i(x)=1$, then either $D_i r_j(x)=1$ or one of the
two square bits is one. In either case at least one of the
four $j$-edges at $x,x^i,-x,(-x)^i$ is marked. As the boundary
edge varies, these groups of four are disjoint for fixed $i$.
The first term counts marks in direction $i$ itself.

When the nonzero square bits all involve some common axis,
[the sharp bound](Axis-Star.md#the-cube-theorem) holds for every
$n$. The proof uses Fourier degree and an antipodal boundary
inequality to keep track of how many different marks a row can
force.

## Sharp through dimension five

**For $1\le n\le5$, we have $b_n=2^{n-1}$.** In particular an
odd graph satisfying the matrix identity on four-sets of ten
points needs at least 42 vertices. For $n=6$ with all $r_i=0$
there must be at least 22 marks.

It suffices for the first assertion to rule out at most 15 marks
on $Q_5$. A solution in a smaller dimension lifts by copying its
bits and marks across new directions, with zero new edge bits
and constants. Each lift doubles its size. The upper bound in
every dimension was given after (1).

### Finite reduction

Use bit indices starting at zero. In dimension five take
$m\le15$, and in dimension six take $m\le21$. The following
reductions describe the [generator](square_cases.py).

* Choose direction zero maximizing $|R_i|$. If all are empty,
  (1) gives a nonzero ordered square. Put it in directions
  $0,1$ and take the origin at a marked 0-edge there.
* Otherwise translate some element of $R_0$ to the origin.
  Represent opposite pairs by the smaller of the two binary
  integers on the remaining bits. Enumerate subsets containing
  zero of size at most $\lfloor m/2\rfloor$ satisfying (2).
  Discard images of earlier sets under bit permutations and
  translations taking an element to zero. For the other
  directions impose only $|R_i|\le |R_0|$.
* For $R_0=\{0\}$ use its boundary in each direction $j>0$.
  For $R_0=\{0,1\}$ do the same for $j>1$. For each such
  direction select one required marked edge at a corner
  $0,1,2^n-2,2^n-1$ of the original cube, by (2). Translating
  by one of these four corners preserves $R_0$ and puts a most
  frequent selection first. Permuting the indicated directions
  sorts the selections. These choices allow extra marked edges.

* Move $\delta$ to direction one. Set $f_0=0$ on the face
  $x_{n-1}=0$ by an antipodally invariant gradient. Indeed
  prescribe $D_0 p=f_0$ there and extend $p$ by $Bp=p$.
  Next set edge bits to zero on a spanning tree of the face
  $x_0=x_{n-1}=0$, joining each nonzero vertex to its parent
  by clearing its lowest set bit. Integrate the edge bits on
  this tree, extend the potential by independence of $x_0$
  and by antipodal invariance, and add its gradient. This
  preserves the previous zeros.

The remaining clauses impose the defining parities and support
implications, with redundant instances of (1), the square sum
and the boundary implications of (2). Each forbidden bit pattern
gives one clause. In (1) we need only the disjunction of the
displayed terms for the orders used. The count routine recursively
splits a list and forces its $j$th output when at least $j$
inputs are true, up to the requested threshold. This follows by
adding the counts from its children. Conversely the exact
threshold bits satisfy every such clause. Thus forbidding the
output at one above the budget encodes the upper bound.

For the six-dimensional cases with largest pair set of size
one, take a solution with fewest marks and then fewest pair
flags, among all six-dimensional solutions. Only here the
generator adds the [minimality consequences](#curl-and-removing-a-flag)
and excludes directions of size zero or one or of size two
at distance one, four or five by [the two-slab argument](Two-Slabs.md#assigning-centers-to-opposite-slabs).
The latter uses only the independent dimension-five run.
This extra reduction is for testing the unrestricted minimum.

### Replay

Use CaDiCaL 2.1.2 on Linux and the
[standalone checker](square_rup.cpp). In the examples `cadical`
is on the path, or pass its path via `--solver`. The proof is
streamed and requires no permanent disk space.

```sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
python3 -B square_cases.py 5 --checker /tmp/square_rup
python3 -B square_cases.py 6 --checker /tmp/square_rup --stop 1
python3 -B square_cases.py 6 --checker /tmp/square_rup --start 18
```

For each new clause the checker assumes the negation of all
its literals. It accepts only positive references to earlier
clauses which become unit successively and finish in a
contradiction. Inductively every accepted clause follows from
the generated formula. Deletions can be ignored. Success requires
deriving the empty clause. The solver status alone is insufficient.

In dimension five the cases for $\varnothing,\{0\},\{0,1\},
\{0,3\},\{0,1,2\}$ numbered $1,11,7,1,1$ respectively and
all 21 proofs passed, with 463,469 checked inferences. The first
of the 34 six-dimensional cases, $R_0=\varnothing$, passed with
64,164 inferences. Cases 18 through 33, $|R_0|\ge2$, passed
with 1,260,395 checked inferences. Thus any example with at most
21 marks in dimension six must have some opposite-pair flag,
with at most one in each direction. The [two-slab projection](Two-Slabs.md#removing-one-axis)
also uses $b_5=16$ to exclude several sparse directions
independently of the six-dimensional computation.
