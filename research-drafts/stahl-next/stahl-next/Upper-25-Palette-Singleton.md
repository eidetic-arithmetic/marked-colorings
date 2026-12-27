# A singleton projection on thirteen ordinary points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On thirteen ordinary points take one distinguished point $y$ and
partition the other twelve points into three quadruples. Give
one proper label to each five-set containing none of the three
quadruples. Let $O$ be the names used and $P(E)$ the names used
at sites disjoint from $E$. If for each ordinary pair $E$
$$
               |P(E)|\le 6+\mathbf 1_{y\in E},
$$
then $|O|\le8$. At equality, two points of the same quadruple
cannot both have the full singleton palette $O$.

This is the pair bound for four genuine rows with one singleton
ordinary projection and three ordinary quadruples. The point in
the singleton projection has no other point with the same row
membership. Every ordinary point belongs to a projection.

## Removing a point of a quadruple

Take $x\ne y$. The twelve points off $x$ have at most two
forbidden ordinary quadruples, and the allowances in the pair
bounds incident to $x$ sum to one. The
[twelve-point core calculation](Upper-25-Palette-Thirteen.md#reducing-the-exceptional-singleton)
applies, with the unique allowance at $y$. Thus $|P(x)|\le8$.
If $|P(x)|=8$, the relative colors have one empty core, three
singleton cores at distinct points, and four colors occurring
on one site each. The relative core degrees are two except at
$y$, where the degree is one. These are the same
[47 shapes](Upper-25-Palette-Thirteen.md#the-47-shapes), with
$y$ taking the place of the partner in a short projection.

## When all quadruple points see at most seven names

Suppose $N=|O|=7+d$ for $d\ge2$ and $|P(x)|\le7$ at each
$x\ne y$. The twelve points other than $y$ have core degree at
least $d$, so $12d\le5N$. This gives $d\le5$. If $d=5$,
equality makes every color a single site and there are too few
sites covered. For $2\le d\le4$ apply the
[core degree test](Upper-25-Palette-Growth.md#core-degree-test)
with $n=13$, three rows and slack $d$. Keep only core sums
at least $12d$. Here we use the individual capacity and forest
filters, which use the slack only in this core sum. The possibilities all have $d=2$ and are
$$
 (z,s,T)=(0,5,4555),\ (0,5,5555),\ (1,4,5555),\ (0,2,3333334),
$$
where $z$ counts empty cores, $s$ counts singleton cores and
$T$ gives all bigger core sizes.

In the first two cases restrict to eight points avoiding all
singleton centers. The four bigger cores cover at most seven
sites there. Three rows omit at most twelve more of the 56
sites.

In the last two cases the total core size equals 24. Each of the
twelve points other than $y$ thus has degree exactly two, and
$y$ has degree zero.

In the $z=1$ case the four singleton centers are distinct.
Otherwise at least ten points avoid them, and four individual
sites and one intersecting color cannot cover the complementary
pairs remaining after omitting the quadruples. Write $U$ for the
nine points outside these four centers. Each of the eight points
of $U$ other than $y$ belongs to two of the four single-site
colors. Some pair $E=\{p,q\}$ therefore has the same two-name
list, since there are only six lists. The other two single-site
colors occur off $E$. The empty-core color occurs there too, on
a five-set of $U\setminus E$ outside the four single sites
and the at most three omissions from a quadruple.

Each singleton color also occurs off $E$. For its center $c$,
take $A$ to be a four-set of $U\setminus E$ and pair the sites
$A+c$ and $U\setminus A$. There are 35 choices. At most five
choices make $A+c$ contain a quadruple, since at most two
disjoint quadruples fit on its eight available points. A row
through $c$ forbids four choices and any other row forbids one.
At most ten choices make $U\setminus A$ contain a quadruple,
and at most four choices make either site one of the four
single sites. Some pair of sites thus remains. The site
$U\setminus A$ must take the empty-core color. The other site
then takes the singleton color at $c$. This gives seven names
off $E$, contradicting its cap of six.

For the $z=0$ case choose one edge in each of the seven cores
of size at least two. Every vertex has at most two incident
edges, with repetitions counted. Break at most two cycles,
retaining a linear forest that hits at least five cores. The
[extension lemma](Upper-25-Palette-Growth.md#adding-four-disjoint-quadruples-to-a-forest)
adds an edge in each ordinary quadruple. Complete to a cycle.
The stable sites use at most four names and require five by
Schrijver's theorem.

## Verification on the exceptional shapes

Fix an eight-name singleton palette at $x\ne y$. Use the
menus of the [thirteen-point tests](Upper-25-Palette-Thirteen.md#verification)
with the allowance at every pair containing $y$. Require the
three ordinary quadruples to partition the complement of $y$.
A selected quadruple permits omission of sites containing it.

If at least one more name occurs globally, every such name
occurs only through $x$. Merging all of them into one preserves
properness and does not increase any pair palette. Test one
extra name. For the other conclusion use no extra name and
require a second point of the quadruple containing $x$ to see
all eight names as well.

Run `leancap-run python3 -B upper25_palette_singleton.py` with
python-sat 1.9.dev27. The [checker](upper25_palette_singleton.py)
replays the two finite arithmetic enumerations and checks the
refutations from Glucose 4 by unit propagation with MiniSat
2.2. As above two patterns have duplicate sites and 45 use
refutations in each test. An optional argument `0` or `1` selects either test.

| Extra names | Patterns | Checked unit-propagation additions |
|---:|---:|---:|
| 0 | 47 | 16,902 |
| 1 | 47 | 15,475 |
