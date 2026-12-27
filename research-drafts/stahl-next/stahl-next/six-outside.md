# Six outside points in a local Kneser coloring

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $U$ have $m\ge13$ points. Color its five-sets with different
names on disjoint sets, using any number of names. A ground sees
the names of its five-subsets. Put $p=m-9$. If every $m-4$ points
see at most $p$ names, then **every $m-6$ points see at most
$p-1$ names**.

This eliminates the six-point complement for every order in the
[one-mark problem](seven-fourteen.md#the-local-problem). It gives a
proof by hand of the seven-ground palette bound there at $m=13$.
The earlier finite result also treats some names unused on the
seven points.

Suppose $D$ of size $d=m-6$ sees $p=d-3$ names $C$. Write
$H=U\setminus D$. Every set using at most two points of $H$ has
its name in $C$. Call the sets with names outside $C$ exceptions.

## Forcing a triple

Use the [merging argument](seven-fourteen.md#a-test-by-merging-names).
On every cyclic order of $U$ with one extra point there must be
two disjoint stable exceptions. Otherwise merge all stable exceptions
into one name. Each stable set using the extra point can be given
a name outside those seen on its $m-4$ ordinary complementary points,
since merging does not increase the number seen. This would color
the stable Kneser graph on $m+1$ points with $p+1$ names, one short
by Schrijver.

Thus each of the two exceptions uses three points of $H$. For any
triple $X$ in $H$ and two specified points $i,j$ of $D$, put
$$
             i,X_1,Y_1,X_2,Y_2,X_3,j
$$
consecutively, where $Y_1,Y_2\in H\setminus X$ are distinct.
The disjoint stable pair must alternate on the middle five points.
Hence there is an exception using $X$ and avoiding $i,j$.

For every $v\in D$, the $m-4$ points $(D-v)\cup X$ therefore miss
some name of $C$. Assign one such name to $v$. For a fixed $X$,
a set in $D\cup X$ with a name in $C$ must contain **all** points
assigned that name. Call the nonempty groups of assigned points
blocks. Each has size at most five since its name occurs in $D$.

## One or two repeated names

Call a name repeated if its block has size at least two, and free
if it has no block. Let $t$ be the number of repeated names, and
$v$ the number of points in their blocks. There are $v-3-t$ free
names. There must be a repeated name since $d>p$.

A color requiring two specified points disappears on stable sets
if they are made consecutive. Such prescriptions work together
whenever their edges form a linear forest, since its paths can
be completed to a cycle. On $D\cup X$ put $X$ consecutively and
prescribe one pair in each repeated block. Stable sets use at most
two points of $X$, so their names belong to $C$. Schrijver requires
$d+3-8=p-2$ names. Thus $t\le2$.

In each case there must be a free name. If there were none,
then for $t=1$ the block would have size four, and for $t=2$ the
two sizes would be two and three. In either case take a triple in
the repeated blocks containing no whole block, and extend by two
points of $X$. It has no possible color.

* For $t=1$ we therefore have a block $B$ of size five, its name
  $b$, and a single free name $u$. Every triple of $B$ with any
  two points of $X$ has name $u$.
* For $t=2$ the two blocks have total size at least six.

Choose one assignment for each triple of $H$. Say triples are
neighbors if they share a pair $P$.

## Comparing two assignments

Write neighboring triples as $X=P+a$, $X'=P+a'$. On the ground
$D\cup P\cup\{a,a'\}$ prescribe the two edges $aa'$ and $P$.
Every stable set uses at most two points of $H$ and is contained in
one of the two triple grounds. All its names belong to $C$, and
Schrijver requires $p-1$ of them. **Two names cannot disappear.**

When a name repeats on both sides, prescribing a pair from each
of its two blocks suppresses it. When a repeated name on the first
side has just a singleton $w$ on the second, prescribe its first
pair and also $wa'$. Indeed any set on the second side outside the
first uses $a'$.

If both sides have two repeated names, their two lists of repeated
names have exactly one name in common.

* They cannot coincide. The four prescribed pairs form the union of
  two matchings. The only possible cycle is an alternating four-cycle.
  At least one block has size at least three, so if necessary change
  one endpoint of its pair to a third point in that block. In a
  four-cycle all four vertices already occur in the two pairs on
  that side, so the new point is outside the cycle. Both names
  would disappear.
* They cannot be disjoint. Use the same four edges just on $D\cup P$.
  All four names disappear, while Schrijver requires $p-3$ there.

We also need the following variant. If $X$ has two repeated names,
one of which repeats on $X'$ too, then the other cannot be a
singleton name on $X'$. Use the two disjoint edges on the first
side, the edge of the common block on the second, and $wa'$ as
above. The third ordinary edge cannot form a cycle with two
disjoint edges. It misses $w$, so the path through $w,a',a$ fits.
Again two names disappear.

## Every pair belongs to a triple with just one repeated name

Otherwise the four triples through some $P$ have four distinct,
pairwise intersecting two-element lists of repeated names. They
share a name $c$, since a triangle provides only three such lists.
Write the other four distinct names as $b_i$. On $D\cup P$,
name $c$ requires the union $A$ of its four blocks, and $b_i$
requires its corresponding block $B_i$.

If $|A|\le3$, each $B_i$ has size at least three. Prescribe an
edge in each of the four $B_i$ in turn. At most three previous
edges cross each cut, so the [linear forest lemma](five.md#a-general-cycle-lemma)
applies. Four names disappear on $D\cup P$, which is impossible.

Let $|A|\ge4$. Pick one edge in each $B_i$. If some vertex lies
in at least three chosen edges, delete it, suppressing those names.
Prescribe an edge of $A$ avoiding that vertex and the remaining
chosen edge if any. All five names disappear on $d+1$ points,
where Schrijver requires $d-7=p-4$ for $d\ge9$. At $d=8$ no name
would remain even for an arbitrary five-set avoiding the two edges.
At $d=7$ there were fewer than five names to start with.

Otherwise the four edges have maximum degree at most two counting
copies. Three can be selected to form a linear forest after repeated
edges are identified. Indeed the simple graph has at most one cycle,
and an edge of any cycle has only one copy. An edge of $A$ can now
be added by the same forest lemma unless one is present already.
Four names again disappear. This proves the assertion.

## Propagation on the six points

Neighboring triples with one repeated name each have the same
free name $u$. It has no common point of $D$ on $D\cup P$, since
it serves every triple of the first block $B$ with $P$. Hence it
must also be free on the second side. Their five-point blocks
coincide too. Different five-sets have disjoint triples, and the
two neighboring triples in $H$ have disjoint pairs, giving disjoint
sets of color $u$. Finally the common block $B$ itself must have
its assigned name $b$, since that name occurs in $D$.

Take a connected component of triples with one repeated name,
under this neighbor relation. It has fixed $u,B,b$. Suppose some
pair $P$ in the component also lies in a triple with two repeated
names. Then **every triple of the component contains $P$**.

Indeed $u$ cannot repeat in that other triple, by its empty
intersection on $D\cup P$. Nor can $b$, by the singleton variant
of the two-assignment argument. So both repeated names there
are singleton names on the one-repeat side through $P$.

Suppose some pair $Q$ occurring in the component misses $P$.
For a singleton $w\in D\setminus B$ on the one-repeat side
through $P$, take any pair $T$ of $B$. The set $w+T+P$ is
forced to have the name assigned to $w$. The only alternative
would be $u$, already used on the disjoint set $(B\setminus T)+Q$.
Varying $T$ shows that the singleton name cannot require two
points of $D$ on $D\cup P$. This contradicts the two repeated
names there. Thus every pair in the component meets $P$, proving
the assertion.

Such a component would actually consist of a single triple.
In one of its triples take a pair $R\ne P$. Some triple through
$R$ omits a point of $P$ and must therefore have two repeated
names. Applying the assertion to $R$ shows every triple of the
component contains both $P$ and $R$.

If both kinds of triples occurred, every component of the first
kind would neighbor one of the second kind by connectivity of the
Johnson graph. Hence all components of the first kind would be
singletons. Since their triples cover every pair, they would
partition the edges of $K_6$ into triangles. This is impossible at
a vertex of degree five. Thus all triples have one repeated name,
with the same $u,B,b$.

## The final contradiction

For any pair $P$ in $H$, the argument using a disjoint $Q$ now
applies. Every pair of $B$ with $P$ and a point $w\in D\setminus B$
has the corresponding singleton name. Thus for any pair $T$ of
$B$ and four-set $Y$ in $H$, the $m-4$ points
$(D\setminus T)\cup Y$ see all $d-5$ singleton names and $u$.
They see at most one further name.

For any pair $R$ of $B$ and triple $X$ of $H$, the name of
$R\cup X$ is outside $C$. It cannot be a singleton name or $b$,
and $u$ occurs on the complementary triple of $B$ with a pair
outside $X$. For fixed $X$, two intersecting pairs $R,R'$ of $B$
avoid a common pair $T$ of $B$, so their names agree by the
preceding window bound. For fixed $R$, neighboring triples $X,X'$
lie in some common $Y$, giving the same conclusion. By connectivity
all these sets have one name, including two disjoint ones. This
proves the theorem.

## Consequence for one marked point

If the price $n-8+w$ with one weight $w$ fails, take the smallest
such $n$ allowing any weight. Then $m=n-1\ge14$ by the
[fourteen-point theorem](one-fourteen.md#theorem). Choose a name on
each ordinary set. The demand on the marked complement gives the
hypothesis of the theorem with $p=m-9$. Conversely a coloring
with this window bound and $b$ names gives a saving at weight
$b-(m-8)$ by using every available name through the marked point.
Here $b\ge m-8$ by Kneser.

For every point $a$ of $U$, some $m-5$ points avoiding $a$ see
$p$ names by minimality applied to $U-a$. Every such ground
has a **five-point complement**, and every one of the $m-5$
points is essential to seeing all $p$ names. All sites using at most
one outside point have one of those names. The next problem is
to exclude this configuration uniformly in $m$.
