# Four columns opposite three disjoint rows

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [deficient four-set notation](Lower-Active.md#assigning-just-the-necessary-incidences)
on sixteen points with arbitrary nonnegative integer weights. Suppose
$m=3$ and the trimmed rows are disjoint of sizes **344 or 444**.
This is impossible. In particular, in the absence of five-cores,
twelve positive entries are impossible. With eleven positive entries
the only remaining case has four empty cores and one double entry.

The proof uses the [signed dual cells](rainbow-pairs.md#images-of-the-dual-cells)
and [first varying column](four-signs.md#detecting-a-change).
A separate symbol for each forbidden row handles the missing ordinary
sites. Its two signs can occur together only far down in the list
of faces. This lets us use the column argument with witnesses only
on specific traces.

## The ordinary sites and the row symbols

Write $P$ for the union of the rows, $p=|P|$, $z=p-8$, $h=e(X)$.
Thus $s_y=e_y$ on $P$ and $s_v=1+e_v$ at the one point $v$ of
$Y\setminus P$ if present. Call the $z$ empty-core colors ordinary.
Let $\mathcal K$ consist of the three row colors and the $h$ colors
absent from $Y$. Call a five-set of $Y$ admissible if it contains
no row. Choose one ordinary color $f(S)$ on every admissible
five-set of $P$. Indeed at such a site only the singleton families
at its points can help the ordinary colors.

Use signed faces $(A,B)$ of $P$, with disjoint positive and negative
sides, omitting the empty face. A symbol pointed toward $A$ is
positive, one toward $B$ negative. A sign introduced at a face is
permitted on every subface. In addition always permit all ordinary
colors in both signs. Allow a symbol for each of the three rows
$R$, pointing toward $A$ exactly when
$$
              B\cap R=\varnothing,\qquad |A\setminus R|\le 5-|R|,
                                                              \tag{1}
$$
and likewise in reverse. These permissions shrink on enlarging a
face. Both signs require **both sides to avoid $R$**, each of
size at most $5-|R|$. A face with no row sign is called clear.

At size $s=|A|+|B|$ we need a chain of dimension $p-s$ in the
signed complex of permitted symbols. Its boundary is the sum of
the chains at the immediate enlargements. Use coefficients modulo
two, commuting with sign reversal, and take a vertex at size $p$.
For $s<p$ the boundary to fill is a cycle by cancellation, with even
augmentation when it has dimension zero. A symbol permitted in
only one sign gives a cone. Otherwise fewer than $p-s$ symbols
suffice to make the boundary zero by dimension.

For nonsmall faces, those with a side of size at least five, label
by $f(S)$ with the corresponding sign if either side contains
an admissible five-set $S$. Otherwise use the symbol of a row
in a five-set of such a side. This is permitted by (1) since
every six-set contains an admissible five-set. Indeed no six-set
contains two rows, and we can break a single row by one deletion.
Make choices in opposite pairs. As in the
[dual cell construction](rainbow-pairs.md#images-of-the-dual-cells),
take the image chains of the subdivided dual cells. In a chain of
faces two labels cannot conflict, by disjointness for ordinary
colors and by the whole row on its side for row symbols.

## Four points on each side

At a clear pair $(A,B)$ of four-sets all $A+i,B+i$ with
$i\in I=P\setminus(A\cup B)$ are admissible. Unless
$$
          f(A+i)=f(B+i)=c_i\quad(i\in I),\qquad
                   c_i\text{ all distinct},                  \tag{2}
$$
the incoming chain is zero. This is the
[degree calculation for two full sides](rainbow-pairs.md#both-sides-full).
Indeed the link is the signed sphere on $I$ and its map on the
subdivision agrees up to homotopy with the map sending
$+i$ to $+f(A+i)$ and $-i$ to $-f(B+i)$. Both maps use ordinary
colors of sets on the indicated sides of the largest face in
each flag. The all-positive facet has a preimage only if all
$f(A+i)$ are distinct. This forces the opposite equalities by
disjointness. Call the clear pairs satisfying (2) rainbow.

For $T\subseteq P$, $2\le |T|\le4$, say $T$ is active if
every five-set with $P$-part $T$ and remaining points in $X$ needs
at least $1+e(S\cap X)$ colors of $\mathcal K$. At a rainbow
pair **both four-sets are active**. Every $A+i$ needs all its
singleton families since only $c_i$ is possible by the other
$B+j$, and likewise on the other side. Thus on the sites with
$P$-part $A$ all ordinary colors and all singleton families at
points of $P\setminus A$ are forbidden. If present, $B+v$ is
admissible and cannot use any ordinary color, by the $A+i$.
It needs every singleton family at its points, excluding also
the ones at $v$. This proves activity since the singleton
families at points of $A$ number $e(A)$.

## Recovering shorter traces

Suppose $(D,E)$ is a **clear** subface of a rainbow pair $(A,B)$.
Then $D,E$ are active when of size at least two. For $D$ we need
only rule out extra help from singleton families at $y\in A\setminus D$.
The site $B+y$ is admissible by (1). It can use at most one
ordinary color. Otherwise take two such colors $c_i,c_j$. Then
$$
                         (A-y)+i+j
$$
is admissible by (1), since it contains $D$ and avoids $E$.
It cannot use $c_i,c_j$ by $B+y$, nor any $c_k$ with $k\ne i,j$
by $B+k$. This is impossible. Hence $B+y$ requires every
singleton family at $y$ and proves the claim.

We will also need activity at a pair $D\subset A$ when $p=11$,
even without clearness of the smaller face. For any
$y\in A\setminus D$ put $y$ between the two points of $D$ on
an eleven-cycle of $P$, making all rows unstable. Indeed start
with the three-point path. For each row with no edge yet, add
an edge inside it avoiding $y$. A row containing $y$ and still
needing an edge has two other points off the path. For a row not
containing $y$ use an edge with at least one point off the path.
The rows are disjoint, so these choices make a linear forest.

The eleven sites of five alternate points, one per start, are
admissible and successive sites are disjoint. An ordinary color
occurs at most five times. If a singleton family at $y$ never
serves a site through $y$ avoiding $D$, the five cycle sites
through $y$ each need two ordinary colors. This requires
$11+5>3\cdot5$ incidences. Thus each such family has a witness
disjoint from $D$ and $X$ as required.

## Three comparison symbols

Introduce further symbols $\alpha,\beta,\gamma$ only at clear
faces. Fix orders throughout, making choices equivariantly.
On active traces keep exactly the required numbers of colors
from $\mathcal K$. Write $w_i=e_i$ for $i\in X$, choosing
a first point $1$ of $X$. At an active four-set $A$ write
$V_i(A)$ for the $1+w_i$ retained colors on $A+i$.
We use two bounds.

* Over active four-sets avoiding an active triple $D$, columns
  $i,j$ together use at most $2+w_i+w_j$ colors. Compare with
  the retained colors on $D\cup(X\setminus\{i,j\})$.
* Over active four-sets avoiding an active pair $F$, column
  $1$ lies in a fixed set $L(F)$ of size $2+w_1$. Take the
  complement in $\mathcal K$ of the retained colors on
  $F\cup(X\setminus\{1\})$.

At a rainbow pair give $\alpha$ the sign toward the greater
vector of columns in lexicographic order, comparing column $1$
first. The vectors differ since otherwise their entries in
distinct columns would be disjoint, requiring $4+h$ colors of
$\mathcal K$. At a clear face of sizes four and three with
both signs of $\alpha$ available, give $\beta$ the sign toward
the four-set.

At a clear face $(D,E)$ of two triples with both signs of
$\beta$ available choose a source of $\beta$ pointing toward
$E$. It gives a four-set $B\supset E$ and two four-sets $A,A'$
extending $D$ with $(A,B),(A',B)$ rainbow and the $\alpha$ signs
opposite. Put
$$
                         H_D=V_1(A)\cup V_1(A').
$$
The first columns differ. Otherwise both equal $V_1(B)$ for
the comparisons to differ, so all entries in each other
column $j$ on $A,A'$ avoid this common first column. The
two-column bound at $E$ forces those entries equal as well.
Thus $|H_D|\ge w_1+2$. Also $V_j(B)$ avoids $H_D$ for $j\ne1$.
Take $H_E$ from the opposite variation in the same way.
The sets $H_D,H_E$ are different since $H_E$ together with
$V_j(B)$ would violate the two-column bound at $D$ if they
agreed. Give $\gamma$ the sign toward the greater of $H_D,H_E$.

On passing to any clear subface $(D_0,E_0)$ with both sides
of size at least two, this comparison is determined by that
subface. Indeed pick pairs $F\subseteq D_0$, $G\subseteq E_0$.
They are active by the shorter-trace argument. Thus
$H_D=L(G)$ and $H_E=L(F)$ by the one-column bound and sizes.
The same conclusion holds at any subface consisting of two
pairs at $p=11$, by the cycle argument.

## Filling all remaining cells

Check the small faces in order of decreasing total size $s$.
If a row symbol occurs in just one sign we can always cone.
For $s\ge5$ no row symbol can occur in both signs, so assume
the face is clear in this range.

* At $s=8$ the rainbow pairs have the sign of $\alpha$ and the
  other boundaries vanish as above.
* At $s=7$ we need fewer than $z+1$ symbols or a cone. Two
  signs of $\alpha$ bring one sign of $\beta$.
* At $s=6$ two signs of $\beta$ require two triples, bringing
  one sign of $\gamma$. Otherwise there are at most $z+1$
  symbols in the absence of a cone.
* At $s=5$ any $\gamma$ has a fixed sign by the comparison at
  subfaces, so at most $z+2$ symbols remain without a cone.

At $s=4$ one double row sign is possible only at $p=11$ with
two pairs. Then $\gamma$ still has at most one sign, leaving
at most $z+3$ symbols without a cone. At $s=3$ at most one
row has both signs, leaving at most $z+4$ symbols. At $s=2,1$
at most two rows have both signs since every point lies in
a row, leaving at most $z+5$ symbols.

Thus every required boundary fills equivariantly. The whole
target has only $z+6=p-2$ symbols, contradicting
[alternating parity](three-marks.md#one-extra-symbol).
This proves the theorem.
