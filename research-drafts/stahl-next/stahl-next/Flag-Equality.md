# Equality in the five-dimensional price

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [matching cube tests](Matching-Squares.md#an-exact-projection)
in dimension five. Let $s_i$ be the number of marked edges on axis
$i$, let $t_i$ count the flagged opposite pairs there, and write
$m=\sum_i s_i$, $T=\sum_i t_i$. Suppose $t_i\le6$ for all $i$.
At equality $m-T=12$ in the [price bound](Flag-Price.md#the-five-dimensional-price),
**on every axis**
$$
             t_i\equiv0\pmod2,\qquad t_i=0\ \text{or}\ s_i=2t_i .
$$
In particular $m$ is even. An axis with a flag has no extra marks.

For example take $\delta_0=1$ and $g_0=[x_1=x_2=0]$ in binary
coordinates, all other constants and bits zero, in the
[curl formulation](Matching-Squares.md#curl-and-removing-a-flag).
Mark the eight edges on axis zero with $x_1\ne x_2$, forming
four flags. On each of axes one and two mark the four edges with
$x_0=0$ and the other of $x_1,x_2$ equal to zero. The only
nonzero square sums are on $0,1$ squares with $x_2=0$ and $0,2$
squares with $x_1=0$. Each has the two required marks.
This realizes $m=16,T=4$.

## Proof by finite reduction

The [minimum of sixteen](Matching-Squares.md#sharp-through-dimension-five)
and $2T\le m$ give $16\le m\le24$. In particular $T=m-12>0$.
Use the [same orbit reduction](Matching-Squares.md#finite-reduction)
with a largest flag set on axis zero. Take all its shapes satisfying
$$
              \lceil(m-12)/5\rceil\le t_0\le\min(6,m-12)
$$
and the opposite-pair boundary test. No marked witness is fixed.
Impose at most $m$ marks and at most $32-(m-12-t_0)$ zero
flag bits outside axis zero. Every equality case is included.

The [additional clauses](flag_equality.py) assert a failure of
the conclusion. For each axis an oddness bit is the sum modulo
two of its eight flag bits. For every edge a witness bit implies
that the edge is marked, its own pair is unflagged and at least
one pair on the same axis is flagged. One clause requires at
least one oddness bit or witness. These conditions respect the
entire reduction, including the choice of a largest direction.

The [independent RUP checker](square_rup.cpp) derived the empty
clause in all 80 cases, with 1,627,789 checked inferences using
CaDiCaL 2.1.2.

| $m$ | Cases | Inferences |
|---:|---:|---:|
| 16 | 6 | 244223 |
| 17 | 6 | 274585 |
| 18 | 9 | 290985 |
| 19 | 9 | 249196 |
| 20 | 10 | 201148 |
| 21 | 10 | 158383 |
| 22 | 11 | 83124 |
| 23 | 9 | 64808 |
| 24 | 10 | 61337 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B flag_equality.py --checker /tmp/square_rup
~~~

## Transferring parity back to six dimensions

In a [projection along $i$](Curl-Projection.md#the-repair-table-in-every-dimension)
with both prices twelve and all projected flag counts at most six,
**every original $t_j$ for $j\ne i$ is even**. Indeed the two
projected bits $x+B',y+B'$ of a group have sum $x+y$ modulo two.
Sum over the groups of axis $j$ and use the theorem in each slab.
This survives any change of representatives of the vertical flags.
A switch at a single reduced vertex in just one slab, on the other
hand, changes the parity in all five directions. If the resulting
counts are still at most six, recovering price twelve after that
switch is impossible.

## Four marks on each live axis

In the theorem suppose also $m=16$, so $T=4$. Then **each
direction has either zero marks or at least four**. In particular
at least one direction is absent.

Take just the six shapes in the first line of the table, with
the same total flag condition. This time [the generator](flag_width.py)
requests a witness axis with at least one mark but fewer than four.
For each possible axis the witness implies a positive clause on
its marks and the negation of the fourth counter output.
At least one witness is required. Every violating axis permits
its witness to be set by using actual counts at each counter.
The [checker](square_rup.cpp) derived the empty clause in all
six cases with 265,045 RUP inferences using the same solver.

~~~sh
leancap-run python3 -B flag_width.py --checker /tmp/square_rup
~~~
