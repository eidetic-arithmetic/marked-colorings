# Separating the directions of the curl

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube, a solution with at most 31 marks has a **connected
curl graph**. The vertices of this graph are the six directions.
Two directions are adjacent if some square in those directions has
nonzero ordinary curl.

The proof uses a bound for partial antipodal parity in smaller cubes.
In particular, flags may occur on both sides of a proposed separation.

## Partial antipodal parity

Let $g_i$ be edge bits on a cube of dimension $d\le5$, and let $p$
be a vertex bit. Write $B$ for opposition in this cube. Require a mark
on each edge at which
$$
                    r_i=g_i+Bg_i+D_i p
$$
is one. The requirement applies to individual edges. Require also a marked edge of each direction on every
square where the ordinary curl of $g$ is one. Then the number of
marks is at least the number of opposite vertex pairs with
$p+Bp=1$.

Put $q=p+Bp$ and $Y=\{q=1\}$. Then $D_iq=r_i+Br_i$,
so every antipodal pair of boundary edges of $Y$ needs at
least one mark. Thus $m\ge|\partial Y|/2$. The indicator of
$Y$ is antipodally invariant, and its nonconstant Fourier
coefficients have even degree. The cube Laplacian therefore
has gap four on this indicator after subtracting its mean:
$$
        |\partial Y|\ge4|Y|(1-|Y|/2^d).
$$
If $|Y|/2^d\le3/4$, this already gives $m\ge|Y|/2$.

If every pair is odd, choose a linear bit $\ell$ of odd
antipodal difference. The bit $p+\ell$ is invariant, so
write it as $h+Bh$. Replace $g$ by $g+Dh$ and $p$ by
$\ell$. The flags are then antipodally invariant and the
[dimension-$d$ minimum](Matching-Squares.md#sharp-through-dimension-five)
applies. The only other cases are one even pair in dimension
four, or one to three even pairs in dimension five.

For these cases the [partial generator](partial_curl.py)
and [ordered RUP checker](square_rup.cpp) fix the orbit shape
of the nonempty even set under translations and axis permutations.
For $k$ even pairs the budget is $2^{d-1}-k-1$. Under a
potential change
$$
                      g\mapsto g+Dq,\qquad p\mapsto p+q+Bq
$$
the requirements and the odd pairs are unchanged. First make $p$
zero on one prescribed half-cube, with the other half determined
by the odd pair bits. An invariant $q$ can then fix $g$ to zero
on a spanning tree of that half-cube.

The generator imposes the one-edge marks and both ordinary square
supports. It also uses the row identity
$$
 \sum_j r_j(x^{<j})+\sum_{i\prec j}c_{ij}(x^{(i,j)})=p(x)+p(Bx).
$$
The notation is that of the [ordinary curl replay](Local-Curl.md#local-equations).
The edge-bit sums on the path from $x$ to $Bx$ and its antipodal
copy equal the curl sum on the strip between the two paths. The
$D_i p$ terms telescope. Each odd row therefore requires at least
one flagged edge or nonzero square bit.

CaDiCaL 2.1.2 and the independent checker give the following
empty-clause derivations.

| Dimension | Even-pair shape | Checked RUP inferences |
|---:|---|---:|
| 4 | $(0)$ | 1423 |
| 5 | $(0)$ | 221949 |
| 5 | $(0,1)$ | 42210 |
| 5 | $(0,3)$ | 26719 |
| 5 | $(0,1,2)$ | 21330 |
| 5 | $(0,1,6)$ | 7898 |
| 5 | $(0,3,5)$ | 5695 |

For replay use:
~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B partial_curl.py 4 --checker /tmp/square_rup
leancap-run python3 -B partial_curl.py 5 --checker /tmp/square_rup
~~~

## Separating a solution into two blocks

Suppose the six directions partition into nonempty $I,J$, with
no cross curl. Write a vertex as $(x,y)$ according to these blocks.
The three-face identity makes every curl internal to $I$ independent
of $y$, since both other kinds of square on an $I,I,J$ face
have zero curl. Every curl internal to $J$ is likewise independent
of $x$.

Take edge lists $g^I,g^J$ by restricting to one slice of each
block and extending constantly in the outside coordinates. The
ordinary edge list $g+g^I+g^J$ has zero curl and hence equals
$Dq$ for a vertex bit $q$. Put $s=q+Bq$, where $B$ now flips
both blocks. Then $s$ is invariant under simultaneous opposition.

In the $I$ slice at $y$ apply partial parity to the list $g^I$
and the vertex bit
$$
                      p_I(x,y)=s(x,y)+\sum_{i\in I}\delta_i x_i .
$$
Its one-sided flag is exactly the original opposite flag at
$(x,y)$, and its square requirements are the original ones in
that slice. The corresponding choice in a $J$ slice is
$p_J(x,y)=s(x,y)+\sum_{j\in J}\delta_j y_j$.

At every vertex the two partial oddness bits sum to one:
$$
\begin{aligned}
 (p_I(x,y)+p_I(-x,y))+(p_J(x,y)+p_J(x,-y))
   &=s(-x,y)+s(x,-y)+\sum_i\delta_i\\
   &=1 .
\end{aligned}
$$
Here $s(-x,y)=s(x,-y)$ by simultaneous opposition. Sum the partial
bounds over all slices on both sides. The number of odd pairs
in each slice is half its number of odd vertices. Every vertex
is odd on exactly one side, so the total number of marked edges
is at least $2^6/2=32$.

## An ordinary-curl star

In any dimension, if every nonzero ordinary curl involves one
fixed direction $v$, there are at least $2^{n-1}$ marks. This
gives a second restriction on the six-cube curl graph.

On each slab perpendicular to $v$, the horizontal edge bits have
zero ordinary curl. Integrate them as a gradient $Dq$ on that slab.
After subtracting the full gradient only the vertical edge list
$h$ remains. Writing $s=q+Bq$, let $s_0$ denote its restriction
to slab zero. Put $p=s_0+\sum_{j\ne v}\delta_j x_j$ on the
reduced cube. The original horizontal flags are the changing
edges of $p$ and $Bp$ in the two slabs. The original vertical
flag is $h+Bh+p+Bp+1$.

Let $S$ be the reduced vertex set of marked vertical edges.
It meets each edge of $\partial h$, the set of edges where
$h$ changes, since its mixed square has nonzero ordinary curl.
In that square a horizontal mark is required as well. Counting
first the mandatory horizontal flags, the number of horizontal
marks is at least
$$
                L=2|\partial p|+
                     |\partial h\setminus(\partial p\cup B\partial p)|.
$$

Take $P$ to be either $p$ or $Bp$, maximizing
$|\partial h\cap\partial P|$, and set $F=h+P$.
Every vertex with $F(x)=F(-x)$ lies in $S$ by the vertical
flag condition. Adjoining at most one vertex for each edge of
$\partial P$ makes $S$ meet every edge in $\partial F$.
The [Boolean boundary bound](Axis-Star.md#an-arbitrary-boolean-function)
therefore gives
$$
   2^{n-1}\le |S|+|\partial P|+|\partial F|\le |S|+L .
$$
For the second inequality, the symmetric difference identity
gives $|\partial P|+|\partial F|
=|\partial h|+2|\partial P\setminus\partial h|$.
The maximizing choice gives
$2|\partial h\cap\partial P|
\ge|\partial h\cap(\partial p\cup B\partial p)|$.
