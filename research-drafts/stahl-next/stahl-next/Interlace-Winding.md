# Winding around a circle of positions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A local inequality for every rank

Let $R$ be any graph of disjoint pairs of $k$-sets on
$n=2k+2$ points, $k\ge2$. Suppose in **every** order
an odd number of edges interlace, with the two sets alternating
on their union. Put the points at circular positions
$0,\ldots,n-1$ in uniform random order, retain just the
interlacing edges and write $d(C)$ for the retained degree.
Put $a(C)$ equal to the sum of the positions in $C$ modulo $n$.

For each retained edge $C,D$ there is a unique
$e(C,D)\in\{-1,0,1\}$ such that
$$
               a(D)-a(C)\equiv n/2+e(C,D)\pmod n .
$$
Indeed in each circular gap of $C$ take the forward distance
to the unique member of $D$ in that gap. The total is $k$ plus
the number of unused points traversed, at most two. In particular
$e(D,C)=-e(C,D)$.

Give a vertex with odd retained degree weight $1/2$. At even
degree sort the retained increments $e(C,D)$ and take the sum of
the larger half minus the sum of the smaller half, **divided by
$n$**. This includes weight zero at degree zero.

**The sum of these weights is at least one in each order.**
Two odd degrees suffice. Otherwise orient each component by an
Euler tour. Summing the congruences on all oriented edges shows
the sum of the increments is $n/2$ modulo $n$, since the number
of edges is odd. At each vertex, subtract the sum of increments
towards its predecessors from the sum towards its successors.
These differences total twice the oriented sum, of absolute
value at least $n$. Each individual difference is at most $n$
times the local weight in absolute value. This proves the claim.

### Computing the expectation locally

At $C$ take the graph $G_C$ of omitted pairs on the $k+2$
exterior points. Its edges are the complements of the neighbors
in those points. The expected weight is the following function
of $G_C$ alone.

* Multiply by $(k+1)^2/\binom{2k+2}k$, the probability that
  $C$ has no consecutive points in the circle. Indeed, marking
  one of its $k$ points, there are $n$ choices of its position
  and $\binom{k+1}{2}$ compositions of $k+2$ into $k$ positive
  gap sizes. All these compositions are equally likely.
* Conditional on this, with probability $2/(k+1)$ take a uniform
  triple of exterior points and let $d$ count the induced edges.
  Otherwise take four uniform exterior points divided uniformly
  into two pairs and let $d$ count the edges across this division.
* Use $1/2$ for odd $d$, zero for $d=0$, and $2/n$ for $d=4$.
  For $d=2$ use $4/(3n)$ in the triple case and $1/n$ in the
  four-point case. Average with the preceding probabilities.

In fact the gaps hold one exterior point each and either one
triple or two doubletons. Exactly the indicated omissions give
interlacing. In a triple the three possible increments are
$-1,0,1$ in random order, giving mean difference $4/3$ for two.
In two doubletons the increments are $-1,0,0,1$ on the four
choices, as zero, one or two extra points precede the chosen
ones. Two choices differing in one gap give difference one.
If they differ in both, the absolute difference is zero or two
with equal probability. This proves the formula.

## Consequences on twelve points

Take a partial proper three-coloring with the
[cone hypotheses](Cone-Squares.md#the-bounds). Every six-set
contains a colored site, each active miss has a private four-face,
and at each inactive miss there is an exterior point common to
all disjoint misses.

**Fewer than 90 misses require one circuit component of inactive
misses containing at least 75 members, with at least six independent
cycles and at least 93 excess incidences above degree two.**
Further, at least 37 members in that component have **all five**
of their four-faces shared with at least two other members.
Any one of the four conditions can therefore be used to prove 90
by exclusion.

### The local calculation

Use the graph from [the square calculation](Cone-Squares.md#the-bounds).
Let $P$ be the four-face incidence matrix with members as columns,
working modulo two. We have $PRP^{\mathsf T}=0$. By the
[block argument](Symplectic-Interlacing.md#a-signed-cycle-with-odd-count)
one may restrict to a single circuit component with odd parity,
still satisfying the identity. The odd parity on this block holds
in every order. Indeed the cycle $Z$ there is invariant under
sign reversal, and the two alternating functions arising from
any two orders have the same sum on $Z$ by the
[recurrence argument](Symplectic-Interlacing.md#the-number-of-signed-labels-needed)
applied to those functions. Deleting edges in this restriction
preserves the fact that each $G_C$ is bipartite on six points
with a seventh isolated.

Let $W_C$ be the support of row $C$ of $RP^{\mathsf T}$.
It consists of the four-sets complementary in the exterior
seven to triples inducing oddly many edges of $G_C$.
Let $t_C$ be the least size of a **nonempty** subset of those
seven points contained in no member of $W_C$. With weights
in units of $1/41580$, the local maxima are

| $t_C$ | 1 | 2 | 3 |
|---|---:|---:|---:|
| maximum expected weight | 405 | 491 | 558 |

There are no larger $t_C$. The zero row with no neighbors
has $t_C=1$ and weight zero. Here is the full
[finite check](interlace_winding.py). Choose a bipartition of
six points of sizes $1+5,2+4,3+3$ and run over every nonempty
subset of its crossing pairs. For the expected weight in units of
$1/83160$, each of the 35 triples contributes 18 for odd degree
and 4 for degree two. Each of the 105 divided four-sets contributes
12 for odd degree, 2 for degree two and 4 for degree four.
All other contributions vanish. These numbers follow from the
formula above with stability probability $1/22$ and conditional
triple probability $1/3$. The check tests containment in the
listed four-sets directly.

### From a row to all five faces

For a face $A$ of $C$ take the set $X$ of exterior points $x$
for which $A+x$ is in the component. Every such row $W_{A+x}$
avoids $x$. Their sum modulo two equals $W_C$ by
$PRP^{\mathsf T}=0$. Hence no member of $W_C$ can contain $X$.
Also $X$ is nonempty since each member of a nontrivial circuit
component belongs to a cycle. Thus every face of $C$ has degree
at least $1+t_C$ within the component.

Write $m$ for its size and $m_i$ for its number of members
with $t_C=i$. The weight inequality gives
$$
               41580\le 405m+86m_2+153m_3 .                     \tag{1}
$$
In particular $m\ge75$, and for $m\le89$ we have
$m_2+m_3\ge37$. Rows with $t_C\ge2$ have union the entire
exterior seven. These rows are therefore nonzero and pairwise
distinct. The columns of $RP^{\mathsf T}$ are cycles, so
nullity $h$ permits at most $2^h-1$ distinct nonzero rows.
This proves $h\ge6$.

Finally distribute the excess $d_A-2$ equally among the $d_A$
members at each nonempty face. A member with $t_C=2$ receives
at least $5/3$ in total and one with $t_C=3$ at least $5/2$.
Thus the excess $E$ satisfies
$$
              6E\ge 5(2m_2+3m_3).
$$
If $m\le88$, (1) gives $E\ge(41580-405m)\cdot5/306>92$.
If $m=89$, then $E$ is odd since all positive face degrees are
at least two and sum to $5m$. For $E\le91$ we would have
$2m_2+3m_3\le109$. With $m_3\le35$ this gives
$86m_2+153m_3\le43\cdot109+24\cdot35=5527$.
The only larger possibility is $m_3=36,m_2=0$, giving 5508.
Both fall below the required 5535. Hence $E\ge93$.
