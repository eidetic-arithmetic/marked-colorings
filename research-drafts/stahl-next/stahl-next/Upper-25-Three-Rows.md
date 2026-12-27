# Three rows opposite a deficient four-set

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $n\ge16$. Suppose $n-9+W$ maximal intersecting five-families
cover each five-set $S$ to demand $1+e(S)$, with nonnegative integral
point weights of sum $W$ bounded by a permutation of $(2,1,\ldots,1)$.
Let $X$ be a deficient four-set, meaning exactly $e(X)$ families
have no members on $Y=V\setminus X$. Suppose no other family has
five extensions of $X$, and at most three have two or more.

Then the restriction to $Y$ has four empty cores and three
four-point cores. The latter cover an eleven-set $P$, with one
point $d$ in two cores and every other point in just one. At $d$
there are $e_d-1$ singleton cores, at points of $P-d$ there are
$e_y$, and at points of $Y\setminus P$ there are $1+e_y$.

Consequently **no such deficient four-set exists**. Indeed $X$
has a point of weight zero or one. Apply [direct activity and
parity](Five-Lift-Direct.md#theorem) in the first case and
[the middle-pair theorem](Five-Lift-Marked.md#theorem) in the
second. Thus each [four-only deficiency](Upper-25-Five.md#theorem)
of a minimum-mass first failure at 17–25 has at least four
nonsingleton nonempty cores.

The [all-weight comparison](Eleven-All-Weights.md#theorem) also
excludes the eleven-point profile without a bound on the weights.

## Nonnegative entries on the complement

Let $b$ count the nonsingleton nonempty cores, $z$ the empty cores,
and $s_y$ the singleton cores at $y$. Put $a_y=1+e_y-s_y$.
The number of nonempty restrictions is $|Y|-5+e(Y)$, so
$a(Y)=b+5+z$. By maximality membership of $X+y$ in a family
present on $Y$ is equivalent to $y$ lying in its core. Consequently
$a_y$ is at most the number of nonsingleton cores through $y$.
Their sizes are at most four. Thus $b+5+z\le4b$.

We have $z\ge1$. Otherwise replace the nonempty restrictions by
stars at points of their cores. The star counts minus the weights
sum to $|Y|-5$, but the five smallest entries sum to at least one
and the fifth smallest is at least one, a contradiction. Hence
$b=2$ or $3$. With $b=2$ we must have $z=1$ and two disjoint
four-cores. Indeed the sum of their sizes equals $a(Y)$, so the
entries equal the degrees. The [submodular bound](Lower-Single-Empty.md#how-many-singleton-colors-can-be-missing)
gives $a_y\le1$. The [two-block argument](Lower-Two-Fours.md#theorem)
excludes the case. Its matchings use just the eight block points
and $X$. All its auxiliary sites use at most two points of
$Y$ outside the blocks, and its singleton comparisons hold for
each such point separately.

Now $b=3$ and $1\le z\le4$. Any eleven-set $U\subset Y$ has
a cycle with an internal edge of every core lying in $U$. There
is at most one pair core since the total size is at least nine.
Use that edge first if present, and apply the [cycle lemma](five.md#a-general-cycle-lemma)
to the other cores, each of size at least three. On the eleven
five-sets of alternate points, one from every cyclic start, each
point occurs five times and each empty-core name at most five
times, since consecutive sites are disjoint. No nonsingleton core
fits, so the empty-core names must supply at least $5a(U)-44$
incidences. Thus $a(U)\le8+z$.

Write $P=\{y:a_y>0\}$ and $p=|P|\le12$. If $p\le11$ and
some entry is negative, choose $U$ containing all the positive
entries and omitting that negative entry. This gives
$a(U)>a(Y)=8+z$. If $p=12$, the three cores must be disjoint
four-sets and all positive entries one. A negative entry would
force $z\le3$. On a cycle of $P$ with an internal edge in each
core, every stable five-set needs an empty-core name. The stable
Kneser graph on twelve points needs four by Schrijver's theorem.
This contradiction proves nonnegativity in all cases.

## Removing the smaller supports

With $z=1$, the submodular bound gives $a_y\le1$ and the positive
support has nine points. The [three-core matching](Lower-Single-Empty.md#three-larger-cores-give-a-matching)
excludes these entries. It works on the nine positive points with
one auxiliary site for each outside singleton center, separately.

For $z\ge2$ keep exactly $a_y$ occurrences of $y$ in the cores,
independently at each point. Call the resulting sets rows. Each
has size at least two since the total size is $8+z\ge10$ and
each size is at most four. A family on $Y$ with a row can still
serve only sites containing that row. At a five-set $S\subseteq Y$
the empty-core demand is at least
$$
                      a(S)-4-\#\{R:R\subseteq S\}.
$$
The graph formed by taking cliques on the three rows has cover
number at least six. Indeed if a five-set $S$ covers the graph,
each row has at most one point outside $S$, and the displayed
demand becomes $8+z-4-3=z+1$. Therefore $p\ge8$. For $p\le6$
omit one point, and for $p=7$ omit two nonadjacent points because
the three rows supply at most eighteen edges. The remaining
support would give a cover of size at most five.

At $p=8,9$ the [four-pair construction](Lower-Active.md#a-matching-for-eight-or-nine-positive-entries)
applies. Hall's condition holds since any two rows cover at least
$p-4\ge4$ points and all three cover $P$. When $p=9$ at most
$z-1\le3$ entries exceed one, and each row contains an entry-one
point since its size is at least $z$. The complementary tight sites
require either two distinct outside points for $p=8$ or the unused
support point and one outside point for $p=9$. To exclude a
singleton centered at any specific outside point, use that point
as one of the outside choices. Only the twelve matching points
and the weights on $X$ occur in the final price contradiction.

If $p=10$ and $z=2$, the rows are disjoint and all entries on
$P$ are one. Pair $P$ with an internal pair in each row and apply
the [weighted split-edge test](Lower-Split.md#application-to-two-empty-cores).
For each $v\in Y\setminus P$ the same opposite four-trace augmented
by $v$ excludes all singleton families centered at $v$.

## Ten points and three or four empty cores

At $p=10$ the only remaining row sizes are $344$ with $z=3$ and
$444$ with $z=4$. Write $w_y=a_y-1$ on $P$. The positive excess
is one unit, two distinct units, or a double unit at one point.
The last case requires $e_y=2$, so all weights on $X$ are at
most one. Otherwise the weights on $X$ are bounded by a
permutation of $(2,1,1,1)$.

Each row has at least two private points. Pair two of them in
each row, then pair the four unused points so every point of
positive excess is paired with a point of zero excess. The
[opposite choices and tight traces](Five-Lift.md#opposite-full-choices)
now work unchanged. Every full choice uses exactly $1+w(A)$
empty-core names and all its singleton families. On a tight
subtrace $D$ inside a tight four-trace $T$, the singleton families
at any $v\in Y\setminus P$ are excluded by the site $R+v$, where
$R$ is the opposite tight four-trace. Each such site needs every
singleton family at its points. The demands passed to the three
row and $e(X)$ absent names are $1+e(I)$ on all required $D\cup I$.

Add stars in those names to complete the weights on $X$ to
$(2,1,1,1)$ when the excess consists of distinct units, or to
$(1,1,1,1)$ for a double excess at one point. The
[ten-point verification](Five-Lift.py) uses the following seed
cases. On the subcube avoiding all positive excess points, the
ordinary palettes are singletons. If they vary, normalize a
change in one of its directions. If there are two distinct units
and the singleton is constant, use the [second normalization](Five-Lift.md#the-finite-test).
With only one excess point and constant singleton, every edge in
its direction has disjoint palettes by complementarity. Every
trace on the other four pairs is therefore tight and lies in a
tight four-trace. The matching price on these four pairs and the
two pairs of $X$ excludes this case for all weights.

For the finite cases, run `leancap-run python3 -B Five-Lift.py --upper`
with python-sat 1.9.dev27. Every full choice meets its ordinary
lower bound with equality, so all the singleton witnesses apply.
For the normalization take one site on the tight four-trace
using the first column of $X$, and one on an opposite tight pair
containing all its excess points plus the other three columns.
Trim just these two lists and put them in consecutive disjoint
blocks of names. The one-way tightness implications and separate
unit-propagation replay are as in the [earlier test](Five-Lift.md#the-finite-test).

| Empty cores | Excess on $P$ | Singleton palettes | Clauses | Checked additions |
|---:|---|---|---:|---:|
| 3 | One unit | Varying | 281,350 | 253,270 |
| 4 | Two units | Varying | 282,623 | 342,070 |
| 4 | Two units | Constant | 282,631 | 40,546 |
| 4 | One double unit | Varying | 235,157 | 124,486 |

## Finishing at eleven or twelve points

For $p=11$ and $z=3$, the rows are disjoint of sizes $344$.
For $p=12$ we must have $z=4$ and disjoint rows of sizes $444$.
Apply the [disjoint-row proof](Lower-High.md#theorem). Its only
use of the outside points is to activate a four-trace at a rainbow
pair. For each such point $v$ the very same $B+v$ test forces
its singleton families individually. The smaller-trace comparisons,
row symbols, and parity proof take place entirely on $P$ and $X$.

The only remaining case is $p=11$, $z=4$, with twelve occurrences
in three rows of size four. Each row is then its full original
core, and exactly one point occurs twice. This proves the profile.
