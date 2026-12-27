# A four-class untouched by changes in a mixed component

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

Use the hypotheses of the [independent color theorem](Singleton-Factor.md#theorem)
on a partial proper three-coloring of five-sets on twelve
points. Allow also the following alternative at any mixed
component of effective exchanges.

* Some color has a class of size four at one member,
  and no change of color at a common exterior point along
  any edge of the component enters or leaves that color.

**There are still at least 90 misses.** The four-class
may be fixed or moving. The proof uses a graph on at most
eight points. Its two colors can interact throughout the
component, with no restriction on the number of varying
points.

Assume at most 89 misses. We prove that every added
component saves either 1496 per member on average, or
734 per member on average with no possible incoming bill
in the [final crossing argument](Singleton-Factor.md#combining-components).
All charges are in units of $1/600$.

## Representing the other two colors

Write 3 for the indicated color. By
[independence of exchanges](Separated-Factor.md#independent-exchanges)
the exterior four-class moves independently of the other
two. Write $U$ for the twelve points, $H$ for the family
of these four-classes, $S$ for its
support, $|S|=4+b$, and $W$ the entire complement of $S$
including any common points of the component. Write
$n=|W|=8-b$. The exteriors are precisely
$$
                     h\cup T,\qquad h\in H,\ T\in\mathcal T,
$$
where $\mathcal T$ is a family of triples in $W$. The
assignment of colors 1 and 2 on $T$ is independent of $h$.
It uses one color twice and the other once.

Color the three edges of $T$ by giving $pq$ the color
**other** than the assignment of the remaining point in
$T$. This is well-defined across all triples. Indeed for
every $D=h-u$ with $u\in h$, the five-set $D+p+q$ has
that edge color. To see this, take the remaining point
of $T$ as one representative, one of $p,q$ of the other
color as a second representative, and $u$ as the third.

Use these edges to make a graph on $W$, leaving other
pairs uncolored. A **pivot** of $T$ is a vertex with
two different incident edge colors in $T$. There are
exactly two, namely the points of the repeated exterior
class. Write $P$ for the set of all pivots and $t=|P|$.
Every colored edge touches $P$. The opposite four-sets
of the component are precisely $D+p$, $p\in P$ and
$D\in\partial H$ the lower shadow of $H$. In particular
$h+p$ has color 3 for all $h\in H$, $p\in P$.

Two closure rules follow.

1. At $p\in P$, any two incident edges $px,py$ of different
   colors give a triple $pxy\in\mathcal T$. Indeed
   $D+p$ has differently colored extensions by $x,y,u$.
   All choices of one extension per color at a given
   opposite set give members of its component by changing
   one representative at a time. In particular $xy$ is
   colored.
2. For $p\in P$ and $py$ uncolored, $D+p+y$ is missed
   for all $D\in\partial H$. A color 1 or 2 would give
   a triple containing $p,y$ by this same argument.
   A color 3 would put $y$ into the support $S$.

Join the two pivots of each triple. This graph on $P$
is connected. In fact the moves of the two-color factor
connect $\mathcal T$, and each such move shares a pivot
via the common opposite set. In particular the colored
graph induced on $P$ is connected.

## Uniformity outside the pivots

Write $O=(\bigcup\mathcal T)\setminus P$, $e=|O|$.
After renaming colors, **every point of $O$ is joined
to every pivot in color 1**, and the graph of color 2 on
$P$ is connected. When $e=0$ both colors are connected
on $P$.

First, some color connects $P$. If color 1 does not,
an edge of color 2 between two color-1 components forces
all edges between those components in color 2. Indeed
move either end along a color-1 path within its component
and use closure rule 1. The new edge is colored and
cannot have color 1. Connectivity of the union now gives
connectivity of color 2.

Name a connecting color 2. If $z\in O$ has a color-1
edge to a pivot, this propagates along every color-2
edge by rule 1. The new edge at $z$ must have color 1
or $z$ would be a pivot in the resulting triple. If
there is any such $z$, no other point of $O$ can have
a color-2 edge, since two outside points cannot occur
together in a triple. This proves the assertion in
this case.

More generally, if color $i$ has no edges to $O$, it
connects $P$. For every edge of the connected graph
joining pairs of pivots, either it has color $i$ or the
two other edges of its triple have color $i$, giving a
path in $P$ in that color. This proves the case $e=0$
and allows renaming if all edges to $O$ have color 2.

The color-1 graph on $P$ has at least one edge. Otherwise
all triples use a color-2 pair of pivots and a point
of $O$. Their exterior assignments then use a fixed
color on $P$ and the other on $O$, contradicting mixing.
In particular $t\ge3$.

If $t+e\le4$, there is at most one point of a member
outside $S$ and the common intersection. This is covered
by [the first two alternatives](Singleton-Factor.md#theorem),
including the case of a fixed four-class. Hereafter
$t+e\ge5$, so $b\le3$. Since consecutive triples in an
exchange path differ in one point, $m=|\mathcal T|\ge3$.

## The two ways to save a column

For $p\in P$ let $a_p,c_p$ be its degrees in colors 1
and 2, including $O$. Closure rule 1 gives
$$
                         2m=\sum_p a_pc_p .                    \tag{1}
$$
At a fixed $h$, each row has type $421$. Use the
[matching charge](Isolated-Exteriors.md#the-prices) 2674
after the same-class erasures, reversing at the omissions
of the two smaller classes. Take no further erasures.

For $a,c\ge1$ with $a+c\le7$ set
$$
    K(a,c)=2400-(7-a-c)w_a,
    \qquad (w_1,w_2,w_3,w_4,w_5)=(480,300,200,150,120).
$$
At $a=6$ the coefficient of $w_a$ vanishes. We claim
that the $m$ rows at $h$ save in total at least
$$
          L=\sum_p a_pc_p\big(K(a_p,c_p)+K(c_p,a_p)\big)      \tag{2}
$$
from these initial charges.

Fix two differently colored edges $px,pq$. Write $a,c$
for the degrees at $p$ in the colors of $px,pq$ in that
order. At $C=U\setminus(h\cup\{p,x,q\})$ take the
direct omission $xu$, $u\in h$, and the disagreement at
$q$. This enumerates distinct charges by varying the
ordered pair of edges, $p$ and $u$. In a matching with
this omission let $y\in C$ be paired to $q$. Put
$A=C+x$. The column at $A^c-q$ can be used to pay for
the disagreement by the
[shared-column calculation](Shared-Columns.md#a-saving-at-a-common-split).

* If $py$ has the color of $pq$, closure gives the
  active row $C-y+q$ with exterior triple $pxy$. It has
  the same direct omission $xu$ and a disagreement at
  $y$. The two contributions cancel in the square with
  colored columns.
* If $py$ has the color of $px$, closure gives the
  active row $A-y$ with exterior triple $pqy$. It omits
  $yq$, whose points have different assignments. This
  is a **reversed** pair. Its already paid direct
  opposite is exactly $A^c-q$.

Thus only the $7-a-c$ other choices of $y$ need a column.
These include points of $S-h$. In each of these cases
any $x'$ other than $x$ with $px'$ the color of $px$
gives a row $A-x'$ with a disagreement at $q$ on the
same column if $x'$ is paired into $h$. The other choices
of $x'$ form a group of size $a-1$ before this pairing
condition. They lie among the four points of $C-y$ and
are matched uniformly to $p$ and the three points of
$h-u$. The rows meeting the pairing condition, together
with $C$, form the same group from each of its members:
$A,p,q,h$ and the color of $px$ stay fixed. Pay equal
shares of one mark for this group. Counting these groups
separately is still an upper bound if several use the
same column.

For $a=1$ the share is one. Otherwise its average is
$$
       \frac{a-1}{4}\frac1{a-1}+\frac{5-a}{4}\frac1a
                   =\frac5{4a}.
$$
There are four choices of $u$ and each $y$ has conditional
probability $1/5$. In units of $1/600$ the original charge
for these choices is 2400, and the remaining charge is
at most $(7-a-c)w_a$. This proves (2) after counting both
orders of the two colors. All rows keep their usual
marks, including the reversed marks and their flags.
The discounts use only direct disagreements with colored
columns and so do not change the blank-column checks.

## The degree count

Put $f=|H|$, $d=|\partial H|$, and let $g$ count four-sets
in $S$ outside $H$ containing a member of $\partial H$.
Use the [connected family bounds](Component-Certificate.md#the-block-sizes)
for these three numbers. Let $k$ count uncolored pairs
touching $P$ in $W$. The following misses are mandatory.

| Profile on $S,W$ | Count | Reason |
|---|---:|---|
| $(b,5-b)$ | $mf$ | component members |
| $(4,1)$ | $gt$ | a neighbor of $H$ and a pivot |
| $(3,2)$ | $kd$ | closure rule 2 |

In the second row, a colored extension of $D+p$ by a
point in $S-h$ forces an exchange removing that point
from the member. Such a move can only replace $h$ by
another set in $H$. Use the maximum at repeated profiles.

The following two outcomes suffice.
$$
\begin{array}{ll}
\text{I.} & L\ge4170m,\\
\text{II.} & b=0,\quad k\ge14,\quad L\ge3408m.
\end{array}
$$
Here is the integer check in [four_pivots.py](four_pivots.py).
Use $0\le b\le3$, $t\ge3$, $e\ge0$, $5\le t+e\le8-b$.
Take every multiset of $t$ pairs $(a,c)$ with
$a\ge\max(1,e)$, $c\ge1$, $a+c\le t+e-1$. For speed
generate in increasing order of contribution to
$2L-4170\cdot2m$ and stop a branch if even repeating
the next contribution cannot give a negative total.

Require (1) to give an integer $m\ge3$. Write
$$
          2i=\sum_p(a_p-e),\qquad 2j=\sum_p c_p .
$$
These count twice the internal edges of each color.
Require $i,j$ integral, $i\ge1$, $j\ge t-1$ and
$i\ge t-1$ if $e=0$. Compute
$$
             k=\frac{t(2n-t-1)}2-i-j-et.
$$
Discard outcome II and all rows with mandatory count
at least 90. The check

~~~sh
python3 -B four_pivots.py
~~~

leaves exactly $b=0$, $e=1$, $4\le t\le7$, with two
degree pairs $(2,1)$ and the remaining $t-2$ pairs
$(1,2)$. Here the only internal edge of color 1 joins
the two vertices with degrees $(2,1)$. Their single
neighbors of color 2 must coincide by rule 1, since
no other internal edge of color 1 is available. That
neighbor has degree only two in color 2. This gives
an isolated three-vertex component of color 2, contrary
to connectivity.

## Paying the bills

In outcome I the average saving is at least
$4170-2674=1496$, enough for all payments. In outcome II
it is at least $3408-2674=734$, enough in the preliminary
packing arguments. In this case $S$ is a fixed four-set
and $kd=4k\ge56$ mandatory misses take three points
of $S$.

Apply the [fixed four-class argument](Active-Row-Closure.md#a-fixed-four-class)
to the remaining sources E through H. At a crossing to
this component the source member contains exactly three
points of $S$, since deleting the shared point gives
an opposite set $D+p$ at the receiver and the receiver
member avoids $S$. Hence every mandatory opposite miss
of the source takes at most two points of $S$. The same
holds at a nonpreserving exchange from F. Indeed the two
nonswap supports of size three are disjoint, so $S$
consists of the removed point of F and its two nonswap
classes. A mandatory opposite miss of F takes at most
one point of those classes besides the deleted point.
A nonpreserving exchange from G can only reach $511$.

Each source has at least 36 mandatory opposite misses,
giving at least $56+36$ overall. Thus no such bill can
occur. Both outcomes now fit the
[combination argument](Singleton-Factor.md#combining-components),
proving the theorem.
