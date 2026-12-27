# Two units with four prescribed rows

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $l\ge14$ points put two units of weight, at $x,y$ or both at
$v$. Call the other $m$ points ordinary. Take the following
prescriptions, called rows.

* There are at most three rows of size four or three, with at
  most one of size three. Call these the protected rows.
* There can also be one more row, containing a marked point and
  at least two ordinary points. Write $Q$ for its ordinary part,
  of size two or three. Allow this row to have size three or four.
* Every ordinary six-set contains a five-set free of rows.

Give each five-set demand one plus its weight, decreased by
the number of rows it contains. Disjoint sites must have disjoint
palettes. Then at least **$l-6$ names** are required. The rows
may overlap. In particular four rows of size four suffice for
this conclusion whenever one meets the marks and the ordinary
six-set condition holds.

The result allows other rows to have been paid first. Indeed
assign a row to a mark in it and decrease the weight at the
mark by one. Dropping that row as well only decreases the
remaining demand. Repeat while the assignments are paid by
distinct units.

## The permitted signs

Suppose there are $b=l-7$ names. Call an ordinary five-set allowed
if it contains no row. Label each allowed site by a single name
it receives. For an ordinary set $D$ let $P(D)$ be the names used
on allowed sites avoiding $D$.

Use [signed dual cells](rainbow-pairs.md#images-of-the-dual-cells)
on the $m$ ordinary points, with coefficients modulo two. For a
nonempty signed face $(A,B)$ write $s=|A|+|B|$. We need a chain
of dimension $d=m-s$, with boundary the sum of the chains at
immediate enlargements, using the signed complex on the $b$
names and one extra symbol for each protected row. Make choices
in opposite pairs under sign reversal and assign a vertex at
$s=m$. This is impossible by
[alternating parity](rainbow-pairs.md#counting-interlacing-pairs)
since the total number of symbols is at most $b+3<m$.

The permitted positive names are $P(B)$, the negative ones $P(A)$.
Permit a protected row $R$ positively if
$$
                     B\cap R=\varnothing,\qquad
                     |A\setminus R|\le5-|R|,
$$
and likewise in reverse. Permissions shrink on enlargement.
At a clear face, meaning one with no permitted row symbols, a
five-set through $A$ avoiding $B$ cannot contain any protected
row, and similarly in reverse. This applies also to mixed sites
using the marked points. At most the one extra row can decrease
their demand.

Here are the filling rules. The incoming chain is a cycle by
two-step cancellation. A symbol with just one permitted sign
gives a cone. When all permitted symbols have both signs the
target is a sphere and a cycle can obstruct filling only when
the number of symbols is $d$. Then the only possible nonzero
cycle is the full sphere. We can use the zero filling when the
incoming chain is zero.

## The large faces

Call a face large if some side has size at least five. At large
faces with $s\ge7$ use simplicial images of the subdivided dual
cells. Label a face by the signed name of an allowed site on one
side if possible. Otherwise label by the signed symbol of a
contained row. In this latter case any side of size at least
five has size exactly five, by the six-set assumption. Thus the
sign is permitted. Labels in a flag cannot conflict. Opposite
ordinary labels come from disjoint sites, and a row used as a
label is wholly contained in its side.

Choose the allowed site on each side as a function of that side
alone. When possible choose one avoiding $Q$, depending only on
the points of that side outside $Q$. Treat $Q$ as empty if there
is no extra row. Thus in any nondegenerate flag with all labels
positive names, growth is always by positive points. Adding a
negative point between positive labels would leave the label
unchanged.

At small faces with $s\ge7$ use a row cone whenever there is
a permitted row. Indeed a row with both signs would require
both sides of size at most two. At a clear face fill in the
ordinary complex. The following count checks that this works.
For two distinct marks, if $D$ is a whole side of size three,
the site $D+x+y$ needs at least two names and needs three unless
it contains the extra row. These names are forbidden in $P(D)$.
For a double mark the corresponding statement concerns $D+v$
for a whole side $D$ of size four. Thus for sizes four and
three we have the following bounds on the smaller palette.

* With distinct marks $m=b+5$, so $d=b-2$. The side $B$
  of size three gives $|P(B)|\le b-2$ by the mixed site
  $B+x+y$. We handle equality below.
* With a double mark $m=b+6$. The bound from the four-set is
  $b-2<d=b-1$.

In the first case suppose $P(A)=P(B)$ has size $b-2$, with
$|A|=4$. The extra row must fit in $B+x+y$, otherwise this site
would need three names. Interchange $x,y$ so the row uses $x$.
Then $A+x$ uses both names outside the common palette. The
incoming cycle has zero coefficient at the all-positive facet.
An enlargement on the negative side cannot supply this facet.
Indeed $B+i+y$ needs two names, avoids $A+x$, and forbids
both its names in $P(B+i)$. The same observation rules out a
positive flag with $d$ distinct names. It would grow only by
positive points, and its first $d-1$ labels would miss the
two names of $B+i+y$ for the last added point $i$. They would
be taken from at most $d-2$ names in the common palette. Thus
the incoming cycle is zero.

With two four-sets and a double mark at least one of the sites
using $v$ needs three, so the bound is $b-3<d=b-2$. With two
four-sets and distinct marks we need only consider equal
palettes of size $d=b-3$. In this case $A+x,B+y$ have only
the three names outside the common palette available, as
do $A+y,B+x$. At least one of these two opposite pairs avoids
the extra row on both sites, since its ordinary part is nonempty
and it uses a mark. The two sites would need four names, a
contradiction.

## A positive facet

We give the calculation that prevents the final low-dimensional
obstructions. Consider a clear face $(A,B)$ with
$$
               |A|=4,\quad
               |B|=\begin{cases}2&x,y\text{ distinct},\\
                                  3&v\text{ double}.
                    \end{cases}
$$
Thus $d=b-1$. Assume $B$ does not contain $Q$ when the extra row
is present. The filling can be chosen to **omit the facet of all
$b$ positive names**.

Indeed if $P(B)$ is smaller than $b$ this holds automatically.
Otherwise $P(A)$ is strictly smaller by extending $A$ with a
marked point. Cone from a positive name outside $P(A)$. We show
that the incoming cycle has no all-positive ridge on $b-1$ names.
An immediate enlargement at $B$ cannot provide such a ridge since
$P(B+i)$ has size at most $b-2$ by the mixed site on $B+i$
with all the marks. The other contributions would have to come
from flags starting at $A+i$ and growing only by positive points.
For the **last** added point $j$ the first $b-2$ labels miss all
the names at the mixed site on $B+j$. Thus this site cannot need
three names, forcing the extra row to occur there. In particular
$j\in Q$. But immediately before adding $j$ the positive side
already has $m-1-|B|$ points. Outside $Q$ at least six remain,
so an allowed site there exists. The labeling rule makes the
last addition repeat its label. This proves the claim.

For distinct marks also consider a clear face of sizes five and
one, again with $d=b-1$. Take the simplicial image chain on this
large face. It too omits the all-positive facet on $b$ names.
In a positive flag the first $b-2$ labels miss the mixed site on
$B+i+j$ for the last two added points $i,j$. Thus the extra row
occurs there and at least one of $i,j$ lies in $Q$. Before
either addition the positive side has $m-3$ points, at least
six outside $Q$. Adding a point of $Q$ repeats a label as before.

## Completion

First suppose the marks are distinct. At size six use a row
cone whenever possible. At clear faces with a large side use
the simplicial chain. At the remaining clear faces one side
has size three or four, so a mixed site gives at least two
names outside its palette. This gives a filling. Use the
positive-facet convention just proved for sizes four and two
and its reversal, and the same convention at sizes four and
three with a double mark in the preceding construction.
In particular, for distinct marks at a clear size-six face
with $B$ nonempty, the only possibility for the all-positive
facet on $b$ names requires $|B|=2$ and $B=Q$. Indeed at
$|B|\ge3$ some mixed or ordinary site containing $B$ or
contained in it excludes at least one name. For $|B|=6$
use the six-set property.

At size five a clear face also has at least one name outside a
palette, while $d=b$, so take zero. At all lower clear faces zero
works by dimension. Continue coning to any row with a single
sign. A double sign on a row of size four requires both sides
of size at most one, and the row of size three, if present,
requires both sides of size at most two. Thus when there is
no row cone the number of possible symbols is at most $d$
below size five. Equality is possible only in two cases.

* At sizes two and two the triple row has both signs.
* At sizes one and one three rows have both signs.

Choose the orientation at these faces so that **no enlargement
with negative side of size two can have this side equal to
$Q$**. Only $|Q|=2$ matters. For two pairs at least one pair
differs from $Q$. For two singletons either one lies outside
$Q$ or both lie inside it, in which case the positive singleton
prevents the negative side reaching $Q$.

In either case the incoming cycle cannot be the whole sphere.
Read a facet with all $b$ ordinary names positive and any signs
on the remaining symbols. Above this face the only chains
below size six have been zero or row cones. Thus a contribution
would require a size-six chain containing all $b$ positive
names, impossible by the preceding convention and the chosen
orientation. A size-six row cone itself misses that facet.
Hence the incoming cycle vanishes, and we take the zero chain.
These choices also give zero on the reversed faces.

Now suppose there is a double mark. At size six the only
possible obstruction without a row cone has two triples,
since $d=b$ and a side of size at least four excludes some
name. Orient this face so $B$ does not contain $Q$. A
contribution to the all-positive facet would have to come
from a coface of sizes four and three in that order. Indeed
on a negative enlargement the extended four-set with $v$
forbids at least two names. The positive-facet convention
excludes the remaining contributions. Thus use zero, and
at smaller faces without a row cone the symbol count is
strictly below $d$ throughout. This completes the impossible
chain construction and proves the theorem.
