# The top obstruction lies inside one row

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Consider the [eleven-point profile](Five-Lift-Eleven.md#theorem)
at sixteen. On $P$ of size eleven there are three four-point rows.
Two meet at $d$ and the third misses both. Call a point private
if it lies in just one row. Use the four ordinary names and
$\mathcal K$ of size $3+e(X)$ from the profile.

There is a mod-two obstruction on an **odd number of unordered
pairs of private points in the same row**. The construction below
works for every choice of column order, first column and ordering
of the sets used to compare triples. In particular the following
necessary conditions hold.

* There are disjoint active four-sets extending the same two
  triples in at least two ways, with opposite column comparisons.
  The first columns on at least one side vary.
* There is a triple $D$ and a pair $F$ with two completions of $F$
  to triples opposite $D$, each supporting both comparisons above.
  Write $P_1(T)$ for the union of first columns of active four-sets
  avoiding $T$, and $w$ for the first weight. Both $P_1(D)$ and
  $P_1(F)$ have size $w+2$ and the latter is strictly greater in
  the chosen order. Of the two completions one keeps $P_1(F)$,
  the other drops one name.

The [last pair test](#the-last-pairs) describes the incidence
conditions on these witnesses. This reduces the remaining
parity question to the bottom two dimensions of the signed faces.
It does not by itself exclude the profile.

## Signed cells and the two facets

Use the [dual cell convention](rainbow-pairs.md#images-of-the-dual-cells)
over $\mathbb F_2$. At a nonempty signed face $(A,B)$ of $P$ of
size $s$ assign a chain of dimension $11-s$ whose boundary is
the sum of the chains of its immediate enlargements. These incoming
sums are cycles by cancellation. Make all choices in opposite pairs.
Use the signed complex on the four ordinary names, three row
symbols and three comparison symbols $\alpha,\beta,\gamma$.
A simplex never contains both signs of the same symbol.

Permit ordinary names in both signs. As in
[the disjoint-row proof](Lower-High.md#the-ordinary-sites-and-the-row-symbols),
allow a row $R$ toward $A$ if
$$
                  B\cap R=\varnothing,\qquad |A\setminus R|\le1,
$$
and symmetrically. A face is clear if neither side has a row
permission. All enlargements of a clear face are clear. At $s\ge3$
no row has both signs. Any one-sided symbol permits coning the
incoming cycle. A comparison sign, once introduced, is permitted
on every subface. Introduce these signs only on clear faces.

A five-set is admissible if it contains no row. On $P$ such a
site needs at least one ordinary name, or two if it contains $d$.
Call the latter sites high and the others low. For a four-set $B$
missing $d$ choose $h(B)$ from the ordinary names of $B+d$ if
admissible, and arbitrarily otherwise.

Label every nonsmall face (one side has at least five points)
by a symbol toward a side of size at least five. When both
qualify use the side **avoiding** $d$ if just one avoids it.
On a side avoiding $d$ choose a name of an admissible five-set
in that side, depending only on the side. On a side containing
$d$ use a high site. If the opposite side $B$ has size four
choose a name different from $h(B)$. If no such site exists use
the row symbol of a row in the chosen side. Indeed in any six-set
there is at most one row, which we can break while keeping $d$
if present. Thus the row rule is used only at size five.

Use the simplicial images of the subdivided nonsmall dual cells.
Labels on a flag cannot conflict since opposite ordinary labels
come from disjoint sites and any row used lies in the labeled side.

At a clear pair of four-sets the incoming chain $z$ is a two-cycle
in the signed sphere on four names. Take any ordinary three-chain
filling it. Define $t(A,B)$ to be the sum of the coefficients of
the all-positive and all-negative facets in this filling. This is
well defined since any two fillings differ by zero or by the whole
sphere. When $t=0$ use the filling missing **both** these facets.
Call a clear pair with $t=1$ critical.

## Reading a critical pair

Put $I=P\setminus(A\cup B)$, of size three. First suppose $d\in I$.
In the incoming flags no positive name is $h(B)$. A low site on
the positive side avoids $B+d$. A high one can be used only while
the opposite side is still $B$. The negative labels similarly
avoid $h(A)$. If these omitted names differ, coning on $-h(B)$
misses both pure facets. Otherwise write $h$ for their common
value. The incoming chain is on the signed sphere on the other
three names. Its degree is $t$, by coning on $-h$.

The [three-name degree calculation](rainbow-pairs.md#both-sides-full)
applies. On the signed sphere on $I$ send $+i$ to the positive
label of $(A+i,B)$ and $-i$ to the negative label of $(A,B+i)$.
The homotopy on the subdivision stays in the three-name sphere
since all labels omit $h$ and on each flag they come from the
corresponding sides of its largest face. Nonzero degree forces
the same three distinct names $g_i$ on the two sides, indexed
by $i$. By disjointness, on each side the two low sites use
exactly their single names and the high site exactly $g_d,h$.

Now suppose $d\in A$. There is still no $+h(B)$. Coning on
$-h(B)$ shows that $t$ is the coefficient in $z$ at the triangle
of negative names other than $h(B)$. Every nondegenerate
all-negative flag must grow $B$ at every step since its labels
depend only on the low side. Put $g_i=f(B+i)$ and let $b$ be
the chosen name on $B\cup I$. For each pair $i,j$ the two flags
through $B+i+j$ cancel if $g_i=g_j$. Otherwise the middle label
must be one of $g_i,g_j$, since the opposite high site $A+k$
for $\{k\}=I\setminus\{i,j\}$ forbids at least two names. The
two flags consequently contribute the triangle $g_i,g_j,b$,
with repetitions interpreted as zero. Summing over the three
pairs proves that $t=1$ requires three distinct $g_i$.

Writing $c$ for the fourth name, every $A+i$ must now have
exactly $g_i,c$, and every $B+i$ exactly $g_i$. In addition
$$
                      b=c\quad\text{or}\quad h(B)=c.             \tag{1}
$$
Indeed if $b$ is one of the three $g_i$ the only surviving
triangle consists of these three names. This completes the
calculation, up to reversing the sides.

## Activity

Call a trace $T$ of size two to four active if every site
$T\cup J$ with $J\subseteq X$, $|J|=5-|T|$, receives
$1+e(J)$ or more names of $\mathcal K$. Both four-sets of
a critical pair are active. Moreover both sides of any clear
subface of the pair are active when of size at least two.

To see this, put $w(T)=1_{d\in T}$. Opposite the four-set $A$
the three sites $B+i$ leave at most $w(A)$ ordinary names.
Their singleton families at all points of the respective sites
are compulsory since the ordinary counts are exact. The site
$B+v$ is admissible by clearness. It has at most $w(B)$ ordinary
names by the three $A+i$ and needs every singleton family there,
including those at $v$. Thus the sites $A+j$ for $j\in X$ can
use only singleton families at their own points, numbering
$e(A)-w(A)$. This proves the claim at size four in both directions.

At sizes two and three [the singleton theorem](Five-Lift-Witness.md#theorem)
already forbids any help away from the center. The same ordinary
bound suffices unless the trace drops $d$ from a four-set $A$
containing it. In that case $B+d$ is admissible for a clear
subface dropping $d$, since the other side lies in $B$ and
the trace misses $B+d$. By (1) the fourth name is used either
on a low site inside $B\cup I$ or on $B+d$. This excludes it
as well. In particular every active triple obtained this way has
an active pair inside it, by retaining $d$ if present and using
the same disjoint witnesses.

## Comparing columns and triples

On each active trace retain exactly the required number from
$\mathcal K$ in each entry. Use $V_i(A)$ for the column indexed
by $i\in X$ at a four-set $A$, and $M_{ij}(D)$ for the entry at
a triple $D$ extended by $i,j$. Write $w_i=e_i$ for $i\in X$.
Fix a first column $1$ of weight $w=w_1$. For any $T$ define
$$
         P_1(T)=\bigcup_{A\cap T=\varnothing} V_1(A)
$$
over active four-sets only. At an active pair $F$ it has size
at most $w+2$ by comparison with the retained palette at
$F\cup(X-1)$. At an active triple $D$ the union of all columns
$i,j$ avoiding $D$ has size at most $2+w_i+w_j$, by comparison
with $M_{kl}(D)$ for the other two indices.

At a critical pair introduce $\alpha$ toward the lexicographically
greater vector of columns. The vectors differ since if equal
the four columns are pairwise disjoint, needing $4+e(X)$ names.

Suppose opposite $\alpha$ signs occur over a clear pair of
triples $(D,E)$. Call a triple rich if $|P_1|=w+2$. The two
triples are active and have active subpairs, so their $P_1$
have size at most $w+2$.

**At least one side varies in the first column across these
critical extensions.** Otherwise the two constant first columns
must agree for the comparison to change. On either side each
other column $j$ avoids this common first column. The two-column
bound at the opposite triple leaves room for just $1+w_j$
names there, fixing that column as well. Thus at least one
triple is rich.

**If both are rich, their sets differ.** Suppose both equal $H$.
Take any critical extension $(A,B)$ of $(D,E)$. For $j\ne1$
the column $V_j(A)$ meets $H$ by the two-column bound at $E$.
Since it avoids $V_1(B)$, it must contain the unique member of
$H\setminus V_1(B)$. Suppose the first columns on the $B$ side
vary, reversing sides if necessary. Then the union of $V_j(A)$
on the $A$ side contains at least two names of $H$. For
$\{1,j,k,l\}=X$ use
$M_{kl}(D)$, avoiding all $H$, and $M_{1j}(E)$, avoiding the
two names by column $k$ on the $A$ side. These two disjoint
sites need $2+e(X)$ names from a set of size $3+e(X)$, impossible.

At such a pair of triples introduce $\beta$ toward the rich
triple if just one is rich, and toward the greater $P_1$ in
any fixed total order if both are rich. At a clear triple and
pair $(D,F)$ with both signs of $\beta$ introduce $\gamma$
toward $D$. Indeed $D$ is rich or every $\beta$ points away.
Any rich completion $E\supset F$ supporting $\beta$ has
$P_1(E)=P_1(F)$ by inclusion and the active pair bound.
Consequently for both signs to occur there must be a rich
completion with $P_1(F)>P_1(D)$ and a nonrich one. At a clear
subface $(G,F)$ of two pairs, $P_1(G)=P_1(D)$ as well. Hence
$\gamma$ can never arrive in both signs at two clear pairs.
At sizes three and one it always points toward the triple.

## The chain check

Fill by coning whenever a row has just one sign. We give the
remaining rules at clear small faces in descending order of size.
The signed complex on $k$ symbols with both signs is a sphere
of dimension $k-1$. A cycle of positive dimension fills except
possibly in the top dimension, where the only nonzero cycle is
the whole sphere.

* At size eight use the specified ordinary filling for $t=0$
  and cone on $\alpha$ otherwise. In both cases neither pure
  ordinary facet occurs.
* At size seven with a positive four-set and negative triple,
  the incoming chain misses the all-negative ordinary facet.
  Indeed an immediate nonsmall enlargement is labeled positive
  at its initial vertex. The size-eight small chains omit the
  facet by construction. With no $\alpha$ the incoming cycle
  is therefore zero. With one sign cone on that sign. With two
  signs fill the three-cycle on the signed four-sphere, choosing
  a filling missing both facets consisting of all four negative
  names and one sign of $\alpha$. Their coefficients agree by
  the boundary rule, so adding the top cycle if needed works.
  Use the reversed normalization for a negative four-set.
* At size six with a four-set and pair, the only possible
  obstruction is a full sphere on the four names and $\alpha$.
  Both facets just excluded are still absent from the incoming
  chain. With two triples, opposite $\alpha$ signs give the
  one-sided $\beta$ and otherwise there is a cone or too few
  symbols.
* At size five the only difficulty would be both signs of both
  $\alpha$ and $\beta$. This requires a triple and pair, giving
  the one-sided $\gamma$.
* At size four, opposite $\gamma$ signs are impossible by the
  comparison above. Without a one-sided symbol there are at most
  six symbols, fewer than $11-4$. At size three there are at
  most seven, fewer than $11-3$.

## The last pairs

At size two an obstruction needs nine symbols in both signs.
Only sizes one and one permit a double row sign, and at most
two rows can be double since every point lies in a row. Thus
the points must be private to the same row. For an obstruction
the incoming chain must be the whole signed sphere on the four
ordinary names, all three comparison symbols and the other two
rows. In particular both $\gamma$ signs occur, forcing all the
witnesses in the theorem. Put the assigned chain equal to zero
at each such obstruction and fill normally elsewhere.

At a positive singleton $x$, let $Z_x$ denote the incoming
nine-chain. Its boundary is the sum of the size-two defects
incident to $x$, by two-step cancellation. It is zero if $x$
is not private, and otherwise is the degree of $x$ in the
obstruction graph times the full sphere missing just its own
row $R$. Since $+R$ is allowed but $-R$ is forbidden, there
are no nonzero nine-cycles here. Thus $Z_x$ is exactly the
cone on $+R$ over this boundary, taking zero for a nonprivate
point. Summing over positive singletons gives zero since the
two ends of each edge use the same cone.

Now use [alternating-word parity](rainbow-pairs.md#counting-interlacing-pairs).
The alternating count of either starting sign of the chains
summed over faces alternating from positive starts at one and
is unchanged up to dimension eight. At dimension nine each
unordered obstructed pair contributes one change, since its
two orientations give just one face alternating from positive,
and a full sphere contains one positive-start alternating facet.
The resulting count is zero. Indeed by the word identity it
is the positive-start count on $\sum_x Z_x=0$. This proves
the odd count.

## Two triangles and one graph on four points

In either row through $d$, the graph on the three private
points is empty or the entire triangle. In fact the coefficient
at a facet with both other rows positive, with any fixed signs
of the seven remaining symbols, detects the defect at $(x,y)$.
The only immediate enlargement that can contribute is $(x,yz)$,
where $z$ is the third private point. Adding to the positive
side would require a common point of the two other rows, which
are disjoint. Thus the answer is the same at $(x,y)$ and $(x,z)$.

A full triangle requires $P_1(yz)$ of size $w+2$ **strictly
between two other such sets in the chosen order**, for each
of its three pairs. Indeed the chain at $(x,yz)$ must use
both signs of $\gamma$. These signs descend from clear faces
of sizes three and two, pointing to the triple. With $yz$
on the pair side it has the larger set. With $yz$ in the
triple one also needs the equality of its set with that of
the triple. For this, $yz$ must be active. It already is,
from the first sign and activity of that pair, so equality
follows from inclusion. These considerations apply whenever
a private pair is on both sides of such comparisons.

Choose a pair in each of the two three-point groups. Place
their sets first and last in the total order when they have
the required size and are different. If they coincide, one
extremum suffices. Pairs of smaller size already preclude
a triangle. Thus **there is an order for which an odd number
of the six pairs inside the four-point row are obstructed.**

For distinct $x,y$ in this last row $R$, at every facet with the
other rows both positive the coefficient of their defect is
the sum of the coefficients in the chains at
$$
                 (xd,y), \qquad (x,yz)\quad(z\in R-\{x,y\}).
$$
This is the same row-permission check, now with the common
point $d$. The extra summand is the first place the
three-point argument fails for this group.
