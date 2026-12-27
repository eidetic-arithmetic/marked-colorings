# Give a discount for each forced opposite pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Twenty-six marks on the six-cube

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
**$b_6\ge26$**. Thus every odd disjoint graph of five-sets on
twelve points satisfying $PRP^{\mathsf T}=0$ over $\mathbb F_2$
uses **at least 110 vertices**, by the
[tenfold covering bound translated by sixteen](Witt-Period.md#the-result).
This allows twenty additional colored sites in
[the winding argument](Winding-Deletion.md#the-bound-on-the-remaining-misses).

For each direction $i$ write $s_i$ for its number of marks,
$R_i$ for the pairs of opposite edges where $r_i=1$, and
$t_i=|R_i|$. Call such a pair a flag. Set
$$
 m=\sum_i s_i,\qquad T=\sum_i t_i,\qquad u_i=s_i-2t_i,\qquad
 U=\sum_i u_i=m-2T.
$$
The price of a cube is **$m-T$**. Each of the $U$ marks
outside flags costs one and each entire flag also costs one.
The discount pays for most of the repair after projection.

## The five-dimensional price

On the five-cube,
$$
        \boxed{\quad \max_i t_i\le6\quad\Longrightarrow\quad m-T\ge12.\quad}       \tag{1}
$$
The exception matters. Marking a single direction in full and
flagging all eight of its opposite pairs gives price eight.

Here is a finite proof of (1). We have $m\ge16$ by the
[dimension-five result](Matching-Squares.md#sharp-through-dimension-five),
and for $m\ge24$ we have $m-T\ge m/2\ge12$. For each
$m=16,\ldots,23$ rule out at most $m$ marks together with at
least $m-11$ flags, all $t_i\le6$. Use the
[finite reduction](Matching-Squares.md#finite-reduction) with
direction zero a largest flag set. Keep shapes with
$\lceil(m-11)/5\rceil\le t_0\le6$. No choice of a marked
witness at the origin is made. Of the 32 flag positions outside
direction zero at most $32-(m-11-t_0)$ may be zero.

Run the [generator](flag_price.py) with the
[ordered RUP checker](square_rup.cpp) as in the
[earlier replay](Matching-Squares.md#replay).

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
python3 -B flag_price.py --checker /tmp/square_rup
~~~

The 67 cases give 683,956 checked inferences with CaDiCaL 2.1.2.

| Mark budget | Cases | Inferences |
|---:|---:|---:|
| 16 | 6 | 134138 |
| 17 | 5 | 133524 |
| 18 | 9 | 121400 |
| 19 | 9 | 90652 |
| 20 | 10 | 63498 |
| 21 | 10 | 46835 |
| 22 | 9 | 42091 |
| 23 | 9 | 51818 |

## The price of removing one direction

Use the [curl projection](Curl-Projection.md#the-repair-table-in-every-dimension)
along $i$, with vertical bits $b$ zero off the $t_i$ flags and
one at just one end of each flag. We may choose either end
independently for each flag. Keep horizontal marks and add just
the marks needed by the new pair bits in the two projected cubes.

In any other direction $j$, **each projection has at most**
$$
                          t_j+\lfloor s_i/2\rfloor             \tag{2}
$$
flags. Indeed a group of four horizontal lifts containing any
original flag in direction $j$ can supply only one flag in
that projection. There are at most $t_j$ such groups. In a
group with no original flag we can get a new one only when
$A=B'=1$ in the repair table. Both the reduced edge and its
opposite then meet $S$, since each needs either a nonzero
square or a change in $b$. These are distinct marks on $i$,
and for fixed $j$ the groups are disjoint on the vertical
edges as well.

Suppose now $n=6$ and (2) is at most six for every $j\ne i$.
The two projections have combined price at least 24.
In a group write $w$ for the total number of original horizontal
marks, $x,y$ for the original pair bits as in the repair table.
Compare its combined price with $w$.

* If $x\ne y$, at most one mark is added and one flag is present.
* If $x=y=1$, all four marks are present from the start.
* If $x=y=0$, the price stays at $w$ unless $A=B'=1$.
  In that event both pairs are filled and their combined price
  is two.

Thus the only possible increase occurs in the last event
with $w=0$ or $w=1$. Regard the group as an edge in the
folded five-cube indexing the vertical flags, and distinguish
boundary edges of $R_i$ and internal edges.

* With neither end in $R_i$, the vertical bits vanish.
  Both square bits would be one to give $A=B'=1$, forcing
  $w\ge2$.
* On a boundary edge the two vertical differences are
  opposite. To give $A=B'=1$ one square bit must be one,
  so $w\ge1$. An increase requires exactly one horizontal
  mark, outside every flag. Reversing the choice on the one
  incident flag toggles both $A,B'$. Hence at most one choice
  costs a unit.
* On an internal edge we can avoid any increase by choosing
  $b$ constant between the two flags along the two parallel
  lifts. Otherwise allow an increase of two.

### Orienting the flags

For $t_i\le5$ consider each connected component of $R_i$
separately. On a component with $a$ vertices and $e$ internal
edges make $b$ constant along the lifts of a spanning tree.
The two choices at the root reverse all choices in this
component. Thus we pay for at most half the eligible boundary
edges. There is no interference between different components.

Every cycle of length four lifts to cycles of length four.
Its four steps cannot sum to the all-ones vector on five
bits. Thus we can satisfy all internal edges if the component
has no five-cycle, as there are no triangles. The possible
exception is the five-cycle itself, which has no chord.
Leave at most one edge unsatisfied there. The component's charge
is therefore at most
$$
    \lfloor(5a-2e)/2\rfloor+2[\text{five-cycle}]\le 2a .
$$
For a singleton the floor matters. For $a\ge2$ use $e\ge a-1$
or substitute $a=e=5$. Counting instead the available horizontal
marks outside flags bounds the sum of the boundary charges by
$\lfloor(U-u_i)/2\rfloor$. Thus
$$
 \begin{aligned}
              24&\le m-s_i+2t_i=m-u_i,\\
              24&\le m-s_i+\lfloor(U-u_i)/2\rfloor
                              +2[R_i\text{ is a five-cycle}].   \tag{3}
 \end{aligned}
$$
Each estimate holds for $t_i\le5$ under the bound on (2).

## Applying the prices in all six directions

Suppose $m\le25$. First, every $t_j\le5$. By
[the opposite-pair boundary](Matching-Squares.md#the-boundary-of-the-opposite-pairs),
$$
                  m\ge2t_j+|\partial R_j|
                    \ge 6t_j-t_j^2/4 .
$$
For the second inequality the folded five-cube has 16 vertices,
degree five and adjacency eigenvalues $5,1,-3$ from the even
characters. Subtract the mean from $1_{R_j}$ and use the
Laplacian gap four. The bound exceeds 25 for $6\le t_j\le12$,
and larger sizes already use too many marks.

Every $s_i$ is at least three. If $s_i\le1$, the ordinary
repair costs at most five. If $s_i=2$ with an opposite pair,
it costs at most seven by the
[five-group argument](Curl-Projection.md#an-opposite-pair-in-the-vertical-list).
In either case the two projections together would have fewer
than 32 marks. If $s_i=2$ without an opposite pair then
$t_i=0$ and (2) is at most six. Now (3) gives $24\le m-2$,
also impossible.

Thus $s_i+s_j\le25-4\cdot3=13$ for each pair. Since
$t_j\le\lfloor s_j/2\rfloor$, (2) is at most six everywhere.
The first inequality of (3) now gives $u_i\le1$ for every $i$.
For the second inequality $U-u_i\le5$, whence
$s_i\le3+2[R_i\text{ is a five-cycle}]$. A five-cycle would
itself require ten marks in that direction, so all $s_i\le3$.
This gives $m\le18$ in contradiction to $m\ge24$ from (3).
This proves $b_6\ge26$.
