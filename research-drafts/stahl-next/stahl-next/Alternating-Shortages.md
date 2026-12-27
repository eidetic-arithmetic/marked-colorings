# A short list creates only intervals with full lists

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Thresholds](Opposite-Slices.md#two-distances) ·
[First negative excess](Six-Point-Support.md#result)

## Result

In the actual marked setting with $r+q=n$, consider
either a shortest three-unit or a shortest four-unit
interval. Call a common point list short if its size
is below the equalized weight $s$. Every short list
produces a family of shortest intervals of the other
type by taking corresponding first and last exchanges
and complementing one new endpoint. **On every interval
so produced all common lists are full.** Moreover the
first and last sets of changes for each cell of the
new arrays are identical throughout this family.

## Two blocks

Take disjoint blocks of sizes $2q$ and $2r$, and let
$C,T$ range over half-sized choices in the respective
blocks. A bar denotes complementation within one block.
Put
$$
                 f(C,T)=E(CT,\bar C T)=3-E(CT,C\bar T).
$$
We have $0\le f\le4$. Every shortest four-unit interval
can be written in this form with $f=4$, and every
shortest three-unit interval with $f=0$, by choosing
the blocks suitably. At the two extremes the corresponding
neighbors satisfy
$$
 \begin{aligned}
 f(C,T)=4&\quad\Longrightarrow\quad
     f(C-i+j,T)=2-2(u_i+v_j),\\
 f(C,T)=0&\quad\Longrightarrow\quad
     f(C,T-a+b)=2+2(u_a+v_b).
 \end{aligned}
$$
Here $u,v$ are the shortages of the common lists on
the respective interval. These are the
[four-unit](Opposite-Slices.md#endpoint-lists-at-four-units)
and [three-unit](Signed-Intervals.md#an-additive-array-of-exterior-distances)
array formulas. The four-unit calculation only needs
minimality of $q$ and the upper bound three at distance
$r$ for the displayed equation. Both formulas imply
$u+v\le1$ in each cell, so a short list forces all lists
in the other direction full. In particular there is
always a full list, and both endpoint offsets are
zero or one by the [list comparison](Signed-Intervals.md#one-full-list-centers-both-endpoints).

## Propagation in the free direction

Fix a short row on the initial interval, using columns
as the free direction. For a short column interchange
rows and columns by reversing the original interval.
For each column $j$ denote the first and last neighbors
in that row by $X_j,Y_j$, respectively. They are the
corresponding steps from the two ends of the initial
interval. By the formulas, $X_j,Y_j^c$ form an interval
of the other type.

Let $B_j$ be the full common list in column $j$ of
the initial interval. For distinct $j,h$ the readings
at $X_j,X_h$ differ on the $2s$ names of $B_j,B_h$.
There is no other difference since the two first steps
are full, so the distance is even and at most $2s+1$.
The same holds for $Y_j,Y_h$. Moreover $X_j,Y_j^c$
agree on **all** the $B$-lists. Indeed each name on
one of these lists distinguishes the initial endpoints,
and is changed by both initial steps when its column
is used and by neither otherwise, by disjointness off
a column.

Take any cell of the new arrays, on the other block.
On making this step at $X_j$ its $2s+1$ changes all
distinguish $X_j,Y_j^c$ and thus avoid all $B$-lists.
Make the same step at $X_h$. The new vertices are
neighbors still differing on the $2s$ names from
$B_j,B_h$. Their even distance is again at most $2s$,
so the two change sets agree. The reverse steps at
$Y_j^c,Y_h^c$ give the same conclusion, as claimed.

Thus at a given cell the size of the symmetric difference
between the first and reverse change sets on the new
interval is independent of $j$. It equals two plus twice
the sum of the two shortages. If some new list were
short, taking a cell through it would recover the
original extreme of $f$ for **all** $j$ with the new
block choice fixed. Two of these choices are neighbors
in the original block. But at $f=4$ neighbors changing
$C$ cannot have value four, and at $f=0$ neighbors
changing $T$ cannot have value zero. This proves the
result.
