# Exact denominators at degree four and treewidth three

## Theorem

For every integer $q\ge1$ there is a 2-connected planar graph $G$ with
two nonadjacent marks $a,b$ whose exact price at every fold $s\ge1$
for two prescribed lists $A,B$ of size $s$ is
$$
                  3s+\left\lceil |A\setminus B|/q\right\rceil.
$$
Both $G$ and $G+ab$ have maximum degree at most four, treewidth at most
three and pathwidth at most four. The marks have degree two in $G$.
The graph contains a triangle, so the unmarked prices are $3s$ and
$3s+\lceil s/q\rceil$, respectively. In particular the fractional
chromatic numbers are $3$ and $(3q+1)/q$ in lowest terms. The first fold
at which the joined fractional price is attained is $q$.

Writing $h=\lfloor\log_2(q+3)\rfloor$ and $w$ for the number of ones
in the binary expansion of $q+3$, the construction uses
$$
                         6h-11+3w\le 9h-8
$$
vertices. This meets the logarithmic order bound from the
[fixed-width denominator estimate](../../staging/marked-colorings/papers/01-fractional-chromatic-denominators/planar.tex#L19-L36) with both restrictions
simultaneously. Width two would permit a proper three-coloring after
joining, and maximum degree three excludes joined prices strictly
between three and four by Brooks' theorem.

## A six-vertex step

Use a palette of $3s+\delta$ names, with $\delta\ge0$ integral. An
ordered marked pair has allowance $q$ if every prescription of its
lists extends exactly when their distance $d(A,B)=|A\setminus B|$
is at most $q\delta$. This is a statement on every such palette.

Given inputs $A,B$ with allowance $q$, introduce six new vertices
$C,D,X,Y,U,V$. Put a diamond on tips $B,C$ with common edge $XY$,
a four-cycle $AUDVA$, and the two links $UY,VX$. Return $C,D$.
The new allowance is
$$
                            2q+3.
$$
Identifying the two inputs of this piece in isolation gives the
allowance-three start. Adding $CD$ after that identification produces
the Mycielski graph of a triangle. The construction splits one vertex
of that triangle before attaching the preceding pair.

For necessity set $x=d(A,B)$. Since $U$ avoids $Y,A$, all of
$U\setminus X$ lies either in $B\setminus A$ or outside the triangle
$BXY$. Thus
$$
         |X\setminus U|=|U\setminus X|\le x+\delta,
         \qquad |Y\setminus V|\le x+\delta.
$$
The second bound follows by symmetry. Count $D\setminus C$ on $X$,
on $Y$ and outside $CXY$. Since $D$ avoids $U,V$, these bounds give
$d(C,D)\le 2x+3\delta$.

For sufficiency the following small colorings can be placed on disjoint
palettes. In the table consecutive digits denote the members of a list.

| $s$ | $\delta$ | $A$ | $B$ | $C$ | $D$ | $X$ | $Y$ | $U$ | $V$ |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 0 | 0 | 0 | 0 | 0 | 1 | 2 | 1 | 2 |
| 1 | 0 | 0 | 1 | 1 | 0 | 0 | 2 | 1 | 2 |
| 2 | 0 | 01 | 02 | 02 | 13 | 14 | 35 | 24 | 25 |

With one spare name, each size $m=1,2,3$ admits identical inputs and
disjoint outputs. Take $A=B$ and partition the palette into $B,X,Y$
of size $m$ and a singleton $r$. Pick $b\in B$, $x\in X$, $y\in Y$.
Replace $b,x,y$ by $r$ in $B,X,Y$ respectively to obtain $C,U,V$.
For $D$ take any $m$ members of $\{b,x,y\}$.

Given output distance $t\le\min(s,(2q+3)\delta)$, supply
$\min(t,3\delta)$ units by at most $\delta$ one-spare blocks of
sizes one through three. Supply the remaining $k$ units by
$\lfloor k/2\rfloor$ copies of the last table row and, if needed,
one copy of the middle row. The input distance is then
$\lceil k/2\rceil\le q\delta$. Add $s-t$ copies of the first row
and leave any unused spare names idle. The equality start uses only
blocks with identical inputs. A permutation of the palette matches
the two outputs to their prescribed lists since all four membership
counts are determined by $s,t$ and the palette size. The incoming
allowance now extends the two input lists on that very palette.

## Reading the denominator

Start with a diamond for allowance one. The common edge needs $2s$
names outside the two tips, exactly the condition $d\le\delta$.
To add one to any allowance use the
[unit step](amplifier.md#restoring-the-ends). For inputs $A,B$
make a triangle $BCV$ with links $AD,VD$, returning $C,D$. Indeed
$|D\cap B|\le d(A,B)$ and $|D\setminus(C\cup B)|\le\delta$.
Conversely choose $V$ outside $C\cup D$, then $B$ outside $C\cup V$
with $|B\cap D|=(d(C,D)-\delta)_+$. The latter choice omits as many
members of $D$ as possible from the $s+\delta$ available names.
Take $A$ outside $D$ keeping all of $B\setminus D$.

Read the top three binary digits of $q+3$. For $100,101,110,111$
use respectively the diamond, the diamond and one unit, the identified
six-vertex step, or that identified step and one unit. Their orders are
$4,7,7,10$. Each further zero doubles the current shifted allowance
$q'+3$ by the six-vertex step. Each one doubles it and adds one by
appending a unit. This gives the exact vertex count in the theorem.

## Geometry with both ends included

Include temporary edges $AB,CD$ for the two interfaces of a step.
The previous graph and the new piece can be glued along $AB$ and
the edge erased. Planarity is preserved by drawing the two graphs on
opposite sides of their common edge. For treewidth join bags containing
the edge. In the six-vertex step use a tetrahedron on $A,D,X,Y$ and
place $B,C,U,V$ in its four faces, respectively
$$
                         AXY,\quad DXY,\quad ADY,\quad ADX .
$$
The triangular faces include the outside face. The central bag and
the four face bags enlarged by their inserted vertices give width
three. The identified start contracts the temporary edge $AB$.

In the unit step take the pentagon $ABCVD$ with the chord $BV$
and the temporary edge $CD$ on the opposite side. The bag order
$ABCD,BCDV$ suffices. The diamond with its temporary edge is $K_4$.
For pathwidth start a step with its input pair and introduce
$X,Y,C,U,V,D$ for the six-vertex step or $C,D,V$ for the unit.
Drop a vertex immediately after its last later neighbor, retaining
the output pair to the end. At most five vertices are live at once,
and the paths concatenate. Contract the first edge for the identified
start also in this path decomposition.

Each step uses at most two new edges at either input and returns
two degree-two outputs. The four internal degrees in the six-vertex
step are $4,4,3,3$, and the identified start uses four edges at the
identified vertex. The closing edge adds one at either mark.

The six-vertex step itself survives any single vertex deletion since
its diamond and four-cycle each do and the links have disjoint ends.
In the identified start deleting the merged vertex leaves a triangle
and a path joined by the two links. Any other deletion preserves
connectivity by contraction. The unit step with temporary input edge
contains a spanning cycle. When appending a unit, after a single
deletion the old graph supplies the missing input edge by a path if
both inputs survive. If one is deleted, the new vertices still connect
to the other one. This proves 2-connectivity throughout.

The [finite checks](tight-amplifier.py) verify the local colorings,
the decompositions and the binary construction on sample denominators.
Run with Python 3 and NetworkX.

~~~bash
python3 -B tight-amplifier.py
~~~
