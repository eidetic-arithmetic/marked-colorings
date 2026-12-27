# A whole missing middle set or errors of both signs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Displacements](Rainbow-Transfers.md#two-errors-on-a-single-exchange) ·
[The switching identity](Interlace-Switches.md#a-formula-in-complementary-middle-layers)

## The concentration theorem

Take $k\ge2$, $|U|=2k+2$, $d\ge1$, and nonnegative integer
weights $e_i$ of sum $W$. Suppose $W+2d+1$ intersecting families
cover every $k$-set $C$ at least $d+e(C)$ times. Assign $e_i$
names to each point $i$ disjointly, leaving $2d+1$ names free.
Write $f(C)$ for the number of free names at $C$ and call a
use of an assigned name away from its point a displacement.

For **every** such assignment at least one of these holds.

* Some $(k+1)$-set has both an absent name assigned inside it
  and a present name assigned outside it, in any chosen monotone
  intersecting extension of the assigned families.
* Some $(k+1)$-set $H$ has **every** facet $C$ deficient,
  meaning $f(C)<d$. In the complementary $(k+1)$-set at
  least $d+2$ distinct free names occur on the facets.

The extension need only include all supersets of sites in each
assigned family and preserve intersection in that family.
Equivalently for the proof, assume that two disjoint sites with
displacements always use the **same single outside point** for
all their displacements. Indeed if one displaced name is assigned
in the opposite site, enlarge that site avoiding the point of
one of its own displacements. If the assigned points are distinct
spares, add to the first site the point of the second displacement.
Both operations exhibit errors of both signs.

Thus even the site version forces the second alternative.
For example, it is impossible to save a name with this displacement
condition and at least one facet having $d$ free names in each
middle set. Another sufficient condition for impossibility is
at most $d+1$ distinct free names in each middle set. There is no
restriction on the number of names at a point. For $1\le d\le k$
the usual price is $W+2d+2$ by
[two-name descent](Stahl-Five.md#one-demand-suffices).

## Reduction to lists on three colors

Put $D=\{C:f(C)<d\}$. Each $C\in D$ has a displacement.
Fix a point $j(C)$ of one of its displaced names. Each site
disjoint from $C$ and containing $j(C)$ lacks that assigned
name and has **no** displacement, so has at least $d+1$ free
names. For disjoint $C,B\in D$ the points $j(C),j(B)$ are
the same spare. Every displacement on either site belongs
to that point.

Apply the [list descent](Rainbow-Transfers.md#keeping-one-unit-of-surplus)
$d-1$ times to the free lists alone and erase the lists on $D$.
There remain three colors, with a nonempty list at every site
off $D$, at least two colors where originally $f\ge d+1$, and
all three where $f\ge d+2$.

Each descent also reduces the union of **any** collection of lists
by at least one in size if it is nonempty. If the union contains
neither deleted name its least member disappears. If it contains
one, there is no insertion. If it contains both, the only possible
new name outside the union is the least surviving name outside it.
Thus three colors on the facets of a middle set require at least
$d+2$ original names there. Their complementary middle set has
only deficient facets by disjointness.

Suppose henceforth that no middle set has all three colors.
We first study the graph on $D$ joining disjoint sites.

## All neighbors use the same displaced name

Let $C$ have a neighbor, and put $j=j(C)$. All its neighbors
in $D$ are facets of $U\setminus(C+j)$. For each $a\in C$
the site $C-a+j$ is disjoint from **all** these neighbors
and contains $j$. It has no displacement and lacks every name
displaced by any of them. Two distinct such names force
$f(C-a+j)\ge d+2$, already giving three colors. Thus there
is just one name on the entire neighborhood, and in particular
each nonisolated site has a unique displaced name.

Along a walk these names repeat after two steps. Adjacent names
are distinct by disjointness, so the graph on $D$ is bipartite.
Fix a bipartition. No bound on the number of neighbors was used.

## Comparisons at a split

The following argument only needs proper lists on three colors,
empty on $D$ and nonempty elsewhere, with these properties.

1. No middle set sees three colors.
2. For each $C\in D$ there is a point $j(C)\notin C$ such that
   every disjoint site containing it has at least two colors.
3. The graph on $D$ is bipartite and $j$ is constant along edges.

Let $P(S)$ be the union on the facets of each middle set $S$.
For complementary sets enlarge empty palettes to singletons so
that both palettes are nonempty and still disjoint. This is
possible by 1. We shall choose $a_{C,i}\in P(C+i)$ at every
site $C$ and exterior point $i$.

Off $D$ use one fixed color of $C$ for all $i$. At $C\in D$
write $j=j(C)$. For any distinct $i,h\ne j$ outside $C$ the
site $U\setminus(C\cup\{i,h\})$ has at least two colors by 2.
Hence $P(C+i),P(C+h)$ are forced to be the **same singleton**.
Write $\theta_C$ for this common color and use it at every
$i\ne j$. For isolated $C$ choose arbitrarily at $j$.

If $C,B$ are adjacent in $D$, write $j,p$ for the unused pair,
with $j$ the common designated point. Then $P(C+j)$ avoids
$\theta_B$ on $B+p$ and has at least two colors, by the facets
of $C+j$ containing $j$ and disjoint from $B$. It is precisely
the pair complementary to $\theta_B$. Thus we may choose
$a_{C,j}$ to be the lesser of the two available colors on one
part of the bipartition and the greater on the other, in a fixed
ordering. This makes the two choices at $j$ different whenever
$\theta_C=\theta_B$. In particular there is no disjoint pair
with equal ordered readings at the two unused points and two
different colors in that reading.

## The switching contradiction

Work over $\mathbb F_2$. Choose opposite bits $w$ at complementary
middle sets. Let $J(a,b)$ indicate that $b$ succeeds $a$ in a
cyclic order on the three colors. At complementary $S,T$ choose
bits $u_S(a),u_T(b)$ for $a\in P(S), b\in P(T)$ with
$$
                u_S(a)+u_T(b)=w(S)+J(a,b).
$$
One palette is a singleton, so the equations are consistent.
At every site put
$$
 x_{C,i}=u_{C+i}(a_{C,i})+v_{C,i},\qquad
 v_{C,i}=
 \begin{cases}
   [a_{C,i}\ne\theta_C]& C\in D,\\
   0& C\notin D .
 \end{cases}
$$
Since at most one entry differs from the default at each site,
$v_{C,i}+v_{C,h}=[a_{C,i}\ne a_{C,h}]$.

For disjoint $C,B$ with spares $i,h$ put
$(a,b)=(a_{C,i},a_{C,h})$, $(c,t)=(a_{B,i},a_{B,h})$.
The [switching expression](Interlace-Switches.md#a-formula-in-complementary-middle-layers)
$$
            w(C+i)+w(C+h)+x_{C,i}+x_{C,h}+x_{B,i}+x_{B,h}
$$
now equals
$$
             [a\ne b]+[c\ne t]+J(a,t)+J(b,c).
$$
Here $a\ne t$ and $b\ne c$. If either reading is constant the
sum vanishes, since changing the other color switches the
tournament bit. If both readings vary, the two tournament bits
differ exactly when $(a,b)=(c,t)$. Indeed for $a,b$ distinct the
choices for $(c,t)$ with $c\ne t$ are $(a,b)$ or a replacement
of one entry by the third color. The first has opposite tournament
bits and the replacements have equal bits.

Our choices excluded exactly the nonzero case. This contradicts
the odd interlacing of every graph given by the switching
expression. It proves the concentration theorem.

The residual case has a tricolored split for **every** choice of
the two-name descents. In particular, if two distinct names occur
among the displacements of neighbors of a site $C$, its entire
opposite side off the common point $j$ is deficient, and every
facet of $C+j$ retaining $j$ has all three reduced colors.
