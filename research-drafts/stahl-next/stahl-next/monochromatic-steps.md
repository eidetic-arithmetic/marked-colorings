# Reaching an antipode with one change of sign

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $2k+2$ points retain only the $k$-sets taking at most one point
per pair of an arbitrary perfect matching. Use disjointness for
adjacency. For $2\le k\le7$, arbitrary nonnegative integer weights
of sum $W$, and every positive integer $d$, the price of $d+e(S)$
is at least
$$
                             W+2d+2 .
$$
For $d\le k$ this is exact even on the full ground by the Kneser
upper bound and added stars. In particular this proves every fold
at **rank six on fourteen points** and **rank seven on sixteen**.
It suffices to give each point $q-1$ additional units for fold
$k(q-1)+d$, $1\le d\le k$.

The [two-step estimate](paired-steps.md#theorem) covers $k\le5$.
Here is a reduction in every rank, followed by an exhaustive check
in dimensions seven and eight. The check only concerns two-colorings
of cube vertices and choices of diagonals.

## A path problem

Give the vertices of an $m$-cube signs, opposite at antipodes. Allow
steps along all monochromatic edges. In each square with alternating
signs, choose either diagonal and allow a step along it. Make the
choices antipodally, so opposite squares choose opposite diagonals.
A route must use **no direction twice**, counting both directions
of a diagonal.

The sufficient assertion in dimension $m=k+1$ is that some route
uses $m-1$ directions. Equivalently, one can go from some vertex to
its antipode using each direction once if a single additional edge
of arbitrary signs is allowed. To see the converse, put the exceptional
edge last by moving the prefix ending with that edge to the end,
taking its antipode.

In fact a route using just $m-2$ directions would already suffice.
Write $x,y$ for its ends and $i,j$ for the unused directions.
The vertices $x^i,y^j$ are antipodes, and $x,y$ have the same sign.
One of those single steps extends the route.

## Why a route proves the price

Suppose $W+2d+1$ names suffice and use the
[complementary palettes](paired-steps.md#the-two-diagonals-of-a-square),
first adding stars to equalize each pair at weight $s_i$. Write
$N=2\sum_i s_i+2d+1$ for the number of names. Give $x$ the sign of
$|P(x)|-N/2$, with $P(x)$ its palette of incident names after the
complementary extension.

In direction $i$ the Hamming distance of the endpoint palettes is
at most $L_i=2s_i+1$, with equality requiring their sizes to sum
to $N$. A monochromatic edge thus costs at most $2s_i$ in distance.

**An alternating square in directions $i,j$ has a diagonal costing
at most $2s_i+2s_j$.** Otherwise both diagonal distances are at
least $L_i+L_j-1$. Every path of two sides is then shortest in the
Hamming metric, since any detour costs at least two. For each name
the membership bit on the square must be constant or depend on only
one coordinate. Indeed any other pattern has a two-step path with
two changes of that bit. Consequently the sum of the palette sizes
on one diagonal equals the sum on the other. But alternation makes
one sum greater than $N$ and the other less than $N$.

Use these diagonals, respecting antipodes. The route with a final
arbitrary step has total cost at most $2\sum_i s_i+1<N$, yet its
ends are complementary. This contradiction proves the reduction.
No upper bound on the weights or on the deviation of a vertex size
from $N/2$ has entered.

## A finite test

The path assertion holds for $m=7,8$. Run
`leancap-run python3 -B monochromatic_steps.py` with
`python-sat==1.9.dev27`. The [clause generator](monochromatic_steps.py)
uses signs at one representative per antipodal pair, negated at
the other end. Fix the sign of zero positive and sort the signs of
its neighbors by permuting coordinates.

For a nonempty direction set $J$ of size at most
$u=\lfloor(m+1)/2\rfloor$, let $R(x,J)$ denote a route from $x$
using exactly $J$. Write $y=x^J$. Use one variable under reversal
and opposition, and impose the following necessary clauses in the
absence of the desired path.

* A route requires equal signs at $x,y$. For a singleton this
  suffices too.
* In a square require one of the four edge variables or one of the
  two diagonal route variables. When all sides change sign this
  requires a diagonal.
* Concatenate disjoint routes when the first uses one or two
  directions, at most half of $J$. Try both $x,y$ as starting
  points. This suffices for the recursive implications, since for
  three directions a decomposition into a pair and a singleton
  can be read from the singleton end.
* For two routes starting at the same point on disjoint direction
  sets whose sizes sum to $m-1$, forbid taking both. One could
  reverse the first and append the second. Use sizes $(4,2),(3,3)$
  in dimension seven and $(4,3)$ in dimension eight.

An actual counterexample gives a satisfying assignment by recording
these route indicators. Both clause systems are inconsistent. The
[checker](monochromatic_steps.py) replays each added clause of the
Glucose 4 proof by reverse unit propagation using a separate MiniSat
2.2 instance, ignoring deletions, through contradiction.

| Dimension | Variables | Clauses | Checked additions |
|---:|---:|---:|---:|
| 7 | 3200 | 54887 | 10956 |
| 8 | 10496 | 177672 | 175909 |

The reduction leaves a concrete question for larger cubes. Is one
exceptional step always enough for arbitrary antipodal choices of
the diagonals? A negative answer to this path question would still
leave the metric constraints on actual palettes.
