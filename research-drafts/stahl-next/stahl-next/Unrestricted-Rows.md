# Counting a path at its exact multiplicity

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The graph theorem

In the [graph obstruction on twelve points](Cone-Spectrum.md#an-obstruction-for-a-graph-of-disjoint-pairs)
one can drop the bipartiteness and isolated-vertex requirement
altogether. More precisely let $R$ be a graph supported on
disjoint pairs in a family $\mathcal F$ of $m$ five-sets.
Suppose an odd number of its edges interlace in every order and
$PRP^{\mathsf T}=0$ modulo two for the four-face incidence
matrix $P$ with members as columns. For each ordered edge $D,C$
with unused pair $ij$ assume there is $r\in D$ with
$D-r+i,D-r+j$ both outside $\mathcal F$.

**Then $m\ge91$.** More precisely, writing $N$ for the number
of ordered pairs from $\mathcal F$ meeting in one point, we have
$$
               41580\le315m+5N.                                \tag{1}
$$
The [Johnson spectrum](Cone-Spectrum.md#the-upper-bound-from-the-johnson-scheme)
gives $N\le10m+165m^2/792$, proving the assertion.

For colorings this allows disconnected sets of witnesses, with
only a parity condition on closed walks in the graph of labeled
pairs. See [the application](#a-test-on-labeled-pairs) below.

## Multiplicities one through three

Put $V_D=U\setminus D$ for the ground $U$ and let $G_D$ on
$V_D$ have edges $V_D\setminus C$ for the neighbors $C$ of $D$.

We can first delete all edges incident to any $D$ with row
$D$ of $RP^{\mathsf T}$ zero. This preserves the matrix identity
since the deleted star has the form
$e_D v^{\mathsf T}+v e_D^{\mathsf T}$ with $Pv=0$.
It preserves interlacing parity since the number of interlacing
edges in this star is even in every order. Indeed summing the
alternating indicator on $(D,C-x)$ over $x\in C$ gives the
interlacing bit by the [word identity](rainbow-pairs.md#signed-faces-and-alternating-words),
and the sum on the star vanishes by $Pv=0$. Leave $\mathcal F$
fixed and repeat until every nonisolated vertex has nonzero row.

At such a vertex $D$ take the five sets
$$
              K_r=\{x\in V_D:D-r+x\notin\mathcal F\},\quad r\in D.
$$
They cover the edges of $G_D$, each edge contained in one of
them by hypothesis. They are also allowed in the sense that
none contains a triple inducing an odd number of edges of $G_D$,
by the [matrix argument](Cone-Spectrum.md#paths-with-one-exchange).
Row $D$ being nonzero means some such odd triple exists.

Count paths $C,D,M$ with $C,D$ adjacent and $M=D-r+x\in\mathcal F$,
$x\in C$. For fixed $C,D,r$, put
$$
      e=V_D\setminus C,\qquad b=|e\setminus K_r|,\qquad
      a=7-|K_r|-b .
$$
There are $a$ choices of $M$. The number $t$ of neighbors of
$C$ containing $D-r$ satisfies $1\le t\le1+b$ since besides
$D$ we can only use the extensions by $e\setminus K_r$.

Given a reached ordered pair $C,M$, the middle vertices are
exactly these $t$ neighbors. Indeed $D-r=M\setminus C$ is
recovered uniquely and each neighbor supplies one path.
Hence giving each path weight $2/t$ charges at most $2N$ in
total. Split the charge of the $a$ paths as
$$
         2a/t=(2-t)+\big(2a/t-(2-t)\big).
$$
The first term can be totaled at $C$. For each triple $T$ of
its exterior, let $t(T)$ count the induced edges of $G_C$.
Exactly $t(T)$ choices of $D,r$ have $D-r=V_C\setminus T$,
each with $t=t(T)$. The second term can be bounded below at $D$
using just $e,K_r$. This splitting counts the two terms also
when $a=0$, when they cancel before taking the lower bound.

Specifically, for any graph $G$ on seven points and allowed $K$,
set
$$
 \begin{aligned}
   b_e&=|e\setminus K|,\qquad a_e=7-|K|-b_e,\\
   c_G(K)&=\sum_{e\in G}\min_{1\le t\le1+b_e}
                     \big(2a_e/t-(2-t)\big),\\
   L(G)&=\sum_T t(T)(2-t(T))
             +\min_{K_1,\ldots,K_5}\sum_{s=1}^5 c_G(K_s),
 \end{aligned}
$$
with the minimum over five allowed sets covering all edges,
and the first sum over triples of the seven points.
The calculation gives
$$
              \sum_{D\text{ nonisolated}} L(G_D)\le 2N.         \tag{2}
$$

## Local calculation

Let $z(G)$ be [the expected winding weight](Interlace-Winding.md#computing-the-expectation-locally)
in units of $1/41580$. For every seven-point graph with an
odd triple and an allowed cover as above we have
$$
                       6z(G)-15L(G)\le1890 .                  \tag{3}
$$
The [integer check](unrestricted_rows.py) uses
[the winding coefficient](interlace_winding.py) including both
even and odd retained degrees. For clarity, the check works as
follows.

1. Generate all isomorphism types in order of increasing number
   of vertices. Adjoin one vertex with every possible neighborhood,
   retaining it only if of maximum degree. Every type arises by
   deleting a maximum-degree vertex and then restoring it. Sort
   by degree, marking all permutations within equal-degree blocks
   to avoid repeats.
2. Skip graphs with no odd triple. For every other graph test all
   128 subsets for allowance and compute $3c_G(K)$ with integer
   arithmetic, since $t\in\{1,2,3\}$. Retain only the cheapest
   cost per set of covered edges. A superset at weakly lower cost
   can always replace a subset.
3. Start with cost zero on the empty edge set. Repeat five times,
   adjoining one of the retained edge sets by union and keeping
   the minimum total cost at each union. Skip graphs where the
   full edge set is unreachable. Add three times the triple sum
   to the minimum cost for the full edge set to obtain $3L(G)$.

Run `python3 -B unrestricted_rows.py`. Of 1044 types, four lack an
odd triple, 430 more lack a cover, and 610 are checked. The maximum
left side of (3) is 1890, attained with six edges.
By winding $\sum_D z(G_D)\ge41580$ and isolated vertices contribute
zero. Summing (3) and applying (2) gives (1).

## A test on labeled pairs

In a partial proper three-coloring of the five-sets assume
each six-set contains a colored site and each active miss has
a private four-face. At a miss $C$ let $H_C$ be the graph of
labeled pairs on its seven exterior points. Thus $ij$ belongs
when the other five exterior points are colored, with that color
as label. Activity means $H_C$ has a rainbow triangle.
For each exterior $i$ choose a color $a_i$ on $C+i$,
consistently using one choice per six-set.

**There are at least 90 misses if the following hold at every
inactive miss.**

* Each missing pair in $H_C$ has at least one common neighbor
  in $H_C$.
* On each closed walk of $H_C$ there are evenly many steps
  whose endpoint colors $a_i,a_j$ are 1 and 2 in either order.

The second test is independent of the choice of representatives
and of the two named colors. Indeed on labeled edges changing
$a_i$ can only switch between the two colors avoided by all
labels incident to $i$. In that event all these labels are the
same and every neighboring $a_j$ lies in this same two-color
palette. Thus either every incident step changes its bit or
none does. On any closed walk the three counts of steps between
distinct color pairs have the same parity by counting entrances
and exits at each color.

To prove the test, assume fewer than 90 misses and use the
[private components and the square calculation](Cone-Squares.md#active-misses-already-occur-in-private-components).
At an inactive $C$ put $g_{ij}=[\{a_i,a_j\}=\{1,2\}]$. The
closed-walk condition gives vertex bits $s_i$ with
$g_{ij}=s_i+s_j$ on all labeled pairs. Use sums on paths from
one root per component. On every exterior pair put
$$
                u_{C,U\setminus(C\cup\{i,j\})}=g_{ij}+s_i+s_j .
$$
This vanishes at colored opposite sites. On any triple the
sum of these charges is the rainbow bit of its three vertex
colors. In particular on any missing pair the charge is this
bit for the triple obtained by adjoining **any** common neighbor.
Keep the charges zero on the active side.

Consequently the [two global identities](Cone-Squares.md#the-two-global-identities)
apply, giving the matrix identity and odd interlacing in every
order for $R=\chi+u+u^{\mathsf T}$ on disjoint misses. The
[exclusion of active endpoints](Cone-Squares.md#a-color-test-for-an-edge)
uses only the two colored sites supplied by a common neighbor
at the inactive end. Now for each ordered edge $D,C$ take
a common neighbor $r$ of the unused pair $ij$ at $C$.
Then $r\in D$ and both $D-r+i,D-r+j$ are colored.
The graph theorem gives at least 91 inactive misses, a
contradiction. The proof imposes no restrictions on the
witness sets beyond the two tests.
