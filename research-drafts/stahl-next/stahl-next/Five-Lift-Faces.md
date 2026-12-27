# Weighted completions on eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take a deficient four-set $X$ in the eleven-point profile with
$h=e(X)\le3$ and only unit weights. Use the first column at an
unmarked point of $X$. Prescribe **any pair** $H_0$ of the $3+h$
names in $K$ defined below. We construct comparison signs from
active four-sets and a list $L(F)$ of two names in $K$ for each
active pair $F$. Every source of the final comparison $\gamma$
has an ordered pair of distinct lists, neither equal to $H_0$.
The ordered pair is determined on every size-four subface of
the source.

For **every tournament** on these lists, the construction gives
a symmetric array of bits $e_{xy}$, supported on pairs of distinct
points private to the same row, with
$$
                          \sum_{x<y}e_{xy}=1\pmod 2 .
$$
The tournament only chooses which way the final comparisons point.
The proof uses the same local data and the same row cones for all
tournaments.

## The local setting

Use the [eleven-point profile](Five-Lift-Eleven.md#theorem).
Write $P$ for the eleven points covered by the three rows,
$d$ for the double entry and $v$ for the remaining point of $Y$.
Write $C(S)$ for the palette of the four ordinary names at $S$.
Let $w(S)$ indicate $d\in S$. Every five-set $S$ on $P$ containing
no row is admissible and has $|C(S)|\ge1+w(S)$. Equality forces
the use of every singleton family at its points.

Let $h=e(X)$ and let $K$ consist of the $h$ names absent from
$Y$ and the three row names. Call $T\subset P$ of size two
through four active if at every $T\cup I$ with $I\subseteq X$
and $|T|+|I|=5$, at least $1+e(I)$ names of $K$ occur.
By [the singleton theorem](Five-Lift-Witness.md#theorem), if
sites on $P$ avoiding a pair or triple use all four ordinary
names, that pair or triple is active. Indeed at most $e(T)-w(T)$
singleton families are centered on $T$. To prove activity
of a four-set it suffices to exclude all singleton families off
it and all but $w(T)$ ordinary names.

## Two opposite completions

As in [the disjoint row argument](Lower-High.md#the-ordinary-sites-and-the-row-symbols),
use nonempty signed faces $(A,B)$ of $P$. Permit an extra row
symbol for each row $R$, pointing toward $A$ exactly when
$$
           B\cap R=\varnothing,\qquad |A\setminus R|\le1
$$
and likewise in reverse. Call a face clear if no such sign is
permitted. Thus at a clear face every five-set containing $A$
and avoiding $B$ is admissible, and similarly on the other side.

Consider a clear face with $|A|=4$, $|B|=3$. Let
$J=P\setminus(A\cup B)$ and put
$$
     C_i=C(A+i),\qquad D_{ij}=C(B+i+j)\quad(i,j\in J, i\ne j).
$$
Suppose **each side uses all four ordinary names**, taking the
union of these lists on that side. Then every pair and triple
on either side is active. We claim $A$ is active, and so
is $B+i$ for **at least two** values of $i\in J$.

Each ordinary name appears in at most two of the $C_i$,
since it occurs in some $D_{ij}$ and therefore only $C_i,C_j$
can use it. If $d\in A$, every $C_i$ has size at least two.
Thus each name occurs exactly twice. It can then help only
one $D_{ij}$, too few for six nonempty lists.

If $d\in B$, any two $C_i$ have union of size at most two,
by comparison with the opposite $D$-list. Hence all are singletons,
since one pair of names in a list would contain the whole union.
The four names are distinct. Each $D_{ij}=C_i\cup C_j$.

Otherwise $d\in J$. Any two of the three low lists $C_i$
with $i\ne d$ have union of size at most two, by comparison with
a $D$-list using $d$. Also $C_d$ together with any low list
uses at most three names. If a low list has size at least two
it contains the entire low union, contradicting the use of
four names. All low lists are singletons, and $|C_d|=2$
since a larger $C_d$ would contain every low list. Thus there
are five occurrences, and one name occurs twice. That name's
two indices give two $i$ for which $\bigcup_{k\ne i}C_k$ has size
four.

In all cases
$$
       |C_i|=1+w(A+i),\qquad
       \left|\bigcup_{k\ne i}C_k\right|\ge 4-w(B+i)
                    \quad\text{for at least two }i.              \tag{1}
$$
For these $i$, a mixed site with trace $B+i$ can use at most
$w(B+i)$ ordinary names. All singleton families centered outside
$B+i$ in $P$ are excluded by the $A+k$ with $k\ne i$. At $A+v$,
no row fits and no ordinary name can occur by the $D$-lists.
Thus every singleton family at $v$ must serve there. This proves
activity at $B+i$.

At $A$, a singleton family at $v$ serving a mixed site on $A$
would force every $B+i+v$ to need $1+w(B+i)$ ordinary names.
These sites contain no row since $B+i$ occurs in an admissible
five-set. Each such name must occur only at $i$ among the $C$-lists.
Their total demand exceeds four. A singleton family at $u\in B$
serving the mixed site would increase every $D$-demand by one.
Consequently some three $C$-lists would have pairwise unions of
size at most one, impossible. Indeed take the three low indices
if $d\in J$, and any three if $d\in B$.

For a center $u\in J$, only $D$-lists using $u$ increase their
demand. When $d\in B$, this again forces three identical singleton
$C$-lists. When $d\in J$ we have $u\ne d$ since $s_d=0$.
The two low indices other than $u$ have the same singleton name
by comparison with $D_{du}$. By using $D_{uj}$ with either other
low index $j$, this name must occur also in $C_d$, again impossible.
Thus $A$ is active.

## The comparison signs

Always allow all ordinary names in both signs. A sign introduced
at any face is permitted on all its subfaces. Make choices in
opposite pairs under sign reversal.

At every active trace fix the required numbers of names in $K$.
Write $H_0=\{a,b\}$.
At an active four-set $S$ write $V_i(S)$ for the $1+e_i$ names
at $S+i$, $i\in X$. Start with an unmarked column $1$,
so $V_1(S)$ is a single name. Prefer $a$ over $b$ and $b$
over every other name, ordering those others arbitrarily.
On a tie at $a$, prefer a second column **avoiding** $b$.
On a tie at $b$, prefer a second column **containing** $a$.
Complete this to any total order on the vectors comparing
first columns first. At disjoint four-sets they differ since identical
vectors would have disjoint columns, requiring $4+h$ names.
As in [the earlier comparison](Lower-High.md#three-comparison-symbols)
we have two bounds.

* Over active four-sets avoiding an active triple $D$, columns
  $i,j$ together use at most $2+e_i+e_j$ names, by comparison
  with $D\cup(X\setminus\{i,j\})$.
* Over active four-sets avoiding an active pair $F$, the first
  column lies in a fixed list $L(F)$ of size $2+e_1$, by
  comparison with $F\cup(X\setminus\{1\})$.

At each clear face $(A,B)$ of sizes four and three with all four
names on both sides as above, choose one active completion $B+i$
and give $\alpha$ the sign toward the larger vector on $A,B+i$.

At a clear face of size six with both signs of $\alpha$, there
are two oppositely pointing comparisons of active four-sets
extending this face that **keep one four-set fixed**. With
sizes four and two this is immediate. For two triples $(D,E)$,
use the bipartite graph of active completions on either side.
On the left take the points $x$ outside both triples with $D+x$
active and on the right those with $E+x$ active. Join unequal
points. Every edge permits a comparison, whether or not used
for $\alpha$. Each edge that gave $\alpha$ has an endpoint of
degree at least two by (1). Such edges are in a single component.
Indeed if two edges lie in different components, both cross
pairs of endpoints must be equal as point labels. No third
vertex on either side can occur since it would join the
components. Thus both edges would be isolated. Along a path
of edges between opposite signs there are consecutive opposite
comparisons, as claimed.

Give $\beta$ the sign toward the fixed side, choosing one
such variation. The fixed four-set $S$ contains an active triple,
since all pairs and triples on either side of an $\alpha$ source
are active. If $U,U'$ are the varying four-sets, their first
columns must differ. Otherwise both equal $V_1(S)$ since
the comparisons differ. Thus in each other column $j$ the two
entries avoid that first column, and the two-column bound
at the active triple in $S$ forces the entries equal. This
would give identical comparisons.

Consequently for every pair $F$ on the fixed side of this
size-six face,
$$
                 L(F)=V_1(U)\cup V_1(U').
$$
Every $V_j(S)$ with $j\ne1$ avoids this list.

At a clear face $(D,E)$ of size five with both $\beta$ signs
the sides have sizes three and two. A four-set present would
always be fixed. Take the triple to be $D$. On each side the
list $L$ is constant on its pairs, by taking a $\beta$ source
toward that side. The two constants differ. Indeed choose
the source toward $E$, with fixed four-set $S$ extending $E$
and avoiding $D$. Its column $j\ne1$ avoids the constant from
$E$. The opposite variation realizes the constant from $D$
on first columns of four-sets avoiding $D$. The two-column
bound at $D$ forbids equality.

**Neither constant can be $H_0$.** Otherwise use the $\beta$
variation with this constant on the fixed side. The two varying
first columns are $a,b$. The fixed first column belongs to the
other side's constant, by the pair bound, since the fixed set
avoids that side. The fixed second column avoids $a,b$. Each
varying second column must meet $\{a,b\}$, by the two-column
bound at an active triple in the fixed set. If the fixed first
column is $a$, a varying second column cannot use $a$ by
disjointness from the fixed first site, hence uses $b$. The fixed vector wins both comparisons, even at a
tie in the first column. If the fixed first column is $b$, a
varying second column must use $a$, and the fixed vector loses
both comparisons. At any other name it also loses both.
This contradicts variation.

Assign to this face the ordered pair of constants, in the order
of the two sides. Give $\gamma$ the sign pointing toward the
winner in the chosen tournament, an arbitrary orientation of
each unordered pair of distinct lists. At two pairs this
comparison is consistent since their two lists determine it.

At sizes three and one the ordered pair of lists is consistent too.
Indeed at a source $(D,E)$ of sizes three and two, the
$\beta$ pointing toward $E$ must come from sizes three and three,
on a fixed side $E'\supset E$. The constant on $E$ is the list
on **every** pair of $E'$. Thus every active four-set extending
$D$ has first column in that list, since it avoids some pair of
$E'$. Together these columns exhaust the list by the variation
witnessing $\beta$. Hence both constants are determined by $D$.

## Localizing the first boundary

Use signed dual cells as in [the parity construction](rainbow-pairs.md#images-of-the-dual-cells).
Write $s$ for the total size of a face. The dual cell needs a
chain of dimension $11-s$, with boundary the sum of the chains
at immediate enlargements. Use coefficients modulo two and
commute with sign reversal. At nonsmall faces, with at least
one side of size five or more, choose a signed name of an
admissible five-set on one side when possible. Otherwise choose
the signed symbol of a contained row. Such a side has size
exactly five, since no six-set contains two rows and a single
row can be broken by one deletion. Thus the row permission
holds. Use the simplicial image chains of the subdivided dual
cells with these labels, as in the disjoint row argument.

At a clear small face $T=(A,B)$ of size eight or seven, let
$L_T$ be the signed ordinary complex allowing a positive name
if used on a five-set containing $A$ and avoiding $B$, and
likewise in reverse. Such sites are admissible. These complexes
shrink on passing from size seven to eight. We justify that
the obstruction at size seven vanishes unless both lists
of $L_T$ contain all four ordinary names.

First take $s=8$. On the subdivided boundary relabel each vertex,
a nonsmall enlargement of $T$, using only sites extending the
corresponding side of $T$. These choices land in $L_T$ and
are homotopic to the original labeling in the full ordinary
complex. Indeed on each flag all labels of either map come
from the respective sides of the largest face, so together
they lie in a simplex. Keep the image of the homotopy prism
between the two boundary maps.

The relabeled two-cycle fills in $L_T$. With unequal positive
and negative lists, cone to a name in just one list. With equal
lists of size other than three the complex is a sphere of
dimension other than two. In the remaining case use
[the degree calculation](rainbow-pairs.md#both-sides-full).
The map has the same degree as sending $+i$ to a name on $A+i$
and $-i$ to one on $B+i$ for each of the three free points $i$,
since the same flag argument applies. Nonzero degree would
require three distinct positive names. These force every $B+i$
to have exactly the corresponding name by disjointness, and
likewise every $A+i$. But some site contains $d$.
Add the filling to the prism chain for the required cell.

At a clear face $T$ of size seven, temporarily relabel its
nonsmall enlargements using sites extending its sides, as
above. For each incident small face $U$ of size eight keep
its local filling in $L_U$, replacing its prism with the one
from the temporary labeling to the $U$-labeling. All these
chains lie in $L_T$. Their sum with the temporarily labeled
nonsmall boundary pieces is homologous to the original incoming
cycle in the full ordinary sphere. To see this, take prisms
from the original to the temporary labeling on the nonsmall
boundary pieces. Their side faces cancel in pairs except along
the boundaries of the incident $U$. There the three prisms
between the original, temporary and $U$-labelings together
bound the image of that subdivided boundary times a triangle.
Indeed all three labelings still lie jointly in a simplex on
each flag. This proves the homology claim.

Unless both lists of $L_T$ are full, it has no three-dimensional
homology. Thus any remaining obstruction occurs where
$\alpha$ has been provided.

## Row cones and private pairs

Here are the remaining chain choices, always commuting with
sign reversal. At a small face let $Z$ be the sum of the chains
at its immediate enlargements. As long as the boundary rule has
held above it, $Z$ is a cycle by cancellation. The chains use
ten unsigned symbols, the four ordinary names, the three row
symbols, and $\alpha,\beta,\gamma$.

Whenever a row symbol has just one sign, cone to it, giving
priority to the first such row in a fixed order. In particular
use these row cones independently of the tournament at sizes
four and three. At sizes $s\ge3$ a row sign can never occur in
both directions, since that would require both sides to have
size at most one. Thus it remains to check clear faces there.

* At sizes eight and seven use the preceding construction,
  coning to $\alpha$ at each of its sources.
* At size six, both signs of $\alpha$ give a $\beta$ sign.
  Cone to this sign, or to a single $\alpha$ sign if present
  alone. Otherwise $Z=0$ by dimension.
* At size five, cone to $\gamma$ whenever both signs of
  $\beta$ occur. Without both signs there is again a cone or
  the chain vanishes by dimension. In particular no choice
  through size five uses the tournament except in the
  direction of the $\gamma$ cones.
* At size four a $\gamma$ sign is unique if present. Cone to
  it, or use the zero chain by dimension if none occurs.
  At size three the seven non-row symbols already give
  $Z=0$ by dimension.

At size two only faces $(\{x\},\{y\})$ with $x,y$ private
points of the same row $R$ can lack a row cone. Indeed for
sizes two and zero each row has one sign, and at two singletons
every row containing exactly one of them has just one sign.
The membership vectors agree only on private points of a row.

At such a private pair the symbol for $R$ has neither sign.
Write $C_R$ for the full top cycle in dimension eight on the
other nine symbols. Thus $Z=e_{xy}C_R$ for a bit $e_{xy}$,
since the only nonzero cycle of that dimension is the full one.
Take the chain at this face to be zero, recording the error
$e_{xy}C_R$. Sign reversal gives $e_{yx}=e_{xy}$. Set all
other entries to zero.

## The parity of the errors

At a positive singleton $x$ write $Z_x$ for its incoming
nine-chain. If $x$ is private in $R$, its boundary is
$$
                      \partial Z_x=\sum_y e_{xy} C_R .
$$
The symbol of $R$ is allowed only positively. Thus $Z_x$ is
the cone from $+R$ on this boundary, by the cone identity
since there are no ten-simplices. At $d$ the boundary is
zero and either incident row gives the same conclusion
$Z_d=0$. Consequently
$$
                              \sum_x Z_x=0 .
$$
Indeed each unordered private pair contributes twice with
the same apex. We need cancellation only in this sum, with no
claim that a single $Z_x$ vanishes.

Use the [alternating word calculation](rainbow-pairs.md#counting-interlacing-pairs).
Order the points and the symbols. For $0\le j\le9$ let $x_j$
be the sum of the chains at faces of size $11-j$ whose signs
in order alternate starting positive. Put $x_{10}=0$. The
alternating word identity gives
$$
    \partial x_j=(1+\tau)x_{j-1}+E_j\qquad(1\le j\le10)
$$
with $\tau$ sign reversal. For $j=10$ this uses precisely
$\sum_x Z_x=0$. All $E_j$ vanish except possibly
$$
                      E_9=\sum_{x<y} e_{xy} C_{R(x)},
$$
summing just over private pairs of the same row $R(x)$.
Evaluate the boundary equation with the indicator of faces of
size $j$ alternating from positive on the symbols. The word
identity gives the difference of the alternating counts, both
initial signs allowed, on $x_j$ and $x_{j-1}$. It equals the
evaluation on $E_j$. Each $C_R$ contains exactly one such facet
alternating from positive. The count on $x_0$ is one and that
on $x_{10}$ is zero. This proves the stated odd parity.
