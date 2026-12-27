# Ignoring the pure five-sets on eight points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $V$ have eight points and $T$ five more. Retain only
the five-sets meeting **both** groups. Give any two points
$x,y$ in $T$ arbitrary nonnegative integer weights of sum $W$,
all other weights zero. With disjointness as adjacency the
price of demand $1+e(S)$ is exactly **$W+5$**.

In particular one can omit a whole family of $\binom85=56$
ordinary sites and the site $T$ from the
[thirteen-point problem](thirteen.md#theorem) in this case.
The upper bound uses one star per point of $T$ and the marked
stars. We prove a local alternative on just 378 of the
$\binom{11}5=462$ five-sets in the two-point deletion.

## A restricted local alternative

Write $J=T\setminus\{x,y\}$ and $U=V\cup J$. Color only
those five-sets of $U$ using **one or two** points of $J$,
with different names on disjoint sets. A subset of $U$ sees
a name if it contains a colored site with that name. At least
one of the following holds.

1. Some eight points see four or more names.
2. Two seven-sets with union $U$ see at least three common
   names.

This implies the theorem. Suppose $W+4$ names suffice and
choose one of the available names at each colored site.
In the first case the opposite five-set in $T\cup V$ contains
$x,y$ and at least one point of $V$, so needs $W+1$ names
besides those four. In the second case take the two disjoint
four-point complements within $U$, and extend one by $x$ and
the other by $y$. These disjoint sites both meet $V$ and need
$W+2$ names between them while avoiding three common names.

The alternative strengthens the
[eleven-point bound](local-thirteen.md#a-local-alternative-with-arbitrarily-many-colors).
There is no bound on the number of colors assumed.

## A majority on ordinary four-sets

Label $J$ by $0,1,2$. Let $f_i(X)$ be the color of $X+i$
for a four-set $X\subset V$. We write $X^c=V\setminus X$.
For $i\ne j$,
$$
                   f_i(X)\ne f_j(X^c).
$$
The proof reduces to five cases, each specifying colors on
at most five sites. In each case three distinct names are
numbered $0,1,2$ in the order displayed.

* **Row.** Three different names in one row
  $(f_0(X),f_1(X),f_2(X))$.
* **Corner.** Three different names $f_0(X),f_1(X),f_0(Y)$
  for $X,Y$ differing by an exchange. This covers any three
  entries in a rectangle of two rows and two columns by
  permuting the two rows and the columns.

Suppose both cases absent. Write $g(X)$ for the majority
name in a row. Then $g(X)\ne g(X^c)$ by comparing distinct
columns. Every two adjacent rows with different majorities
use just their two majorities between them. Indeed each
choice of two columns sees both majorities, and a third name
in those columns would give a corner.

If three pairwise adjacent four-sets have three different
majorities, each of the three rows must therefore be constant.
They give one of the next two cases.

* **Star.** Three different names in column zero at three
  extensions of a common triple.
* **Top.** Three different names in column zero at three
  four-sets of a common five-set.

These exhaust Johnson triangles since the exchanges from one
vertex either remove the same point or insert the same point.

Otherwise apply the [even-order winding argument](winding.md#even-order)
to $g$ on four-sets of eight points. There are adjacent
$X,Y$ with $g(X)=g(Y^c)\ne g(Y)=g(X^c)$.
All four rows are constant. For instance the only possible
second name in row $X$ is $g(Y)$, which occurs twice in
row $X^c$ and so is forbidden. Put $D=X\cap Y$.

* **Swap.** The names on $X+0,Y+0,D+\{0,1\}$ are distinct,
  with $X^c+2,Y^c+2$ having the second and first respectively.
  Indeed $D+\{0,1\}$ is disjoint from both sites in column two.

## Finite check

If no eight points see four names, the
[shadow inequality](local-thirteen.md#why-a-finite-palette-suffices)
$15s(g)-7g\ge293$ for a color used $g$ times still applies.
Here $s(g)$ is the Kruskal–Katona lower bound for the number
of eight-sets seeing the color and $1\le g\le210$ by
Erdős–Ko–Rado. Consequently at most
$$
           \left\lfloor\frac{15\cdot 3\binom{11}8-7\cdot378}{293}
               \right\rfloor=16
$$
names occur. Number the remaining names from three in order
of their first sites, ordering sites lexicographically.

Run `leancap-run python3 -B mixed_two.py` for the five
[unit-propagation certificates](local-certificates/).
[The checker](mixed_two.py) uses the
[earlier replay format](local-thirteen.md#certificate-specification).
Take the ordinary points $3,\ldots,10$, $D=345$, $X=3456$,
$Y=3457$. The third row in the star and top cases is $3458$
and $3467$ respectively. Rows of variables, with sixteen
variables each, are the 378 sites, the complements of
four-sets, then the complements of triples. Order each group
by the defining sets in lexicographic order. The first group
is indexed by the sites themselves.

Units give the indicated names. A site sees exactly one name
and propagates it to each observing row. Names from four
onwards at a site require the immediately preceding name
at some earlier site. Disjoint sites cannot share a name.
A seven-set or eight-set sees at most three names since the
first outcome fails. Two seven-sets with disjoint complements
cannot share three names since the second outcome fails.
These clauses suffice in each branch.

| Case | Inputs | Additions ending in contradiction |
|---|---:|---:|
| Row | 75,414 | 6,158 |
| Corner | 67,224 | 4,906 |
| Star | 29,742 | 2,120 |
| Top | 27,556 | 1,682 |
| Swap | 23,666 | 758 |
