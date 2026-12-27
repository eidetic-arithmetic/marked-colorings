# A column and its complementary sites

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take four marked points $1,2,3,4$ of arbitrary nonnegative
integer weights of total $W$ and $m\ge10$ ordinary points.
The price $m-4+W$ for demand $1+e(S)$ persists under all
the following changes together.

* Omit the sites with marked part exactly $12$ or $34$.
* Omit one site on an ordinary pair $Q$ with marks $1,3,4$.
* At the single-mark sites $X+2$ for a collection of pairwise
  disjoint ordinary four-sets $X$ require only **one name
  also present at $X+i$ for some $i\ne2$**. The index and
  name may depend on $X$. For at most one $X$ in the collection
  we may omit $X+2$ altogether.

The star and ordinary coloring can meet even the shared-name
requirements. For example, on the $m+4$ points give $m-5$
points ordinary star names and use one last name for all
five-sets on the remaining nine points. Take all $m-5$ stars
at ordinary points. Then the ordinary name can be chosen the
same on all four $X+i$.

Suppose $p+3+W$ names suffice, $p=m-8$. Use the
[shortened-column proof](nine-centers.md#shortening-column-two)
with the [four-mark notation](four-marks.md#what-remains-to-fill).
Only $K_2(Q)$ is missing among the $K_i$ and only column
$V_2$ is shortened. Trim to demand where intact, keeping
the shared name in the indicated column at each exceptional
four-set. The choices are independent.

## Two shortened sites opposite one another

Compare the vectors of columns $1,3,4$ at two disjoint
four-sets $X,Y$ with the same ordinary list of size $p$.
As in the [four-entry proof](missing-pair.md#four-entries-distinguish-the-two-triples),
if either has a full second column the two vectors differ.
Otherwise, at least one of $X+2,Y+2$ has a shared name.
Say $h$ occurs at $X+2$ and $X+i$ with $i\ne2$. The site
**$Y+i$ is disjoint from $X+2$**, so $h$ cannot occur at
$Y+i$. This distinguishes the vectors even if $Y+2$ is
omitted entirely.

For the other use of disjointness consider two triples with
the same ordinary list $D'$ of size $p+1$ and identical
four-entry tuples. Keep the same intersections $U_i$ of
the two entries containing $i$. They are pairwise disjoint,
with $|U_i|\le w_i$ for at least two indices. All columns
on a four-set extending one triple and avoiding the other
are in $U_i$ outside $D'$. In particular a small index
different from two excludes an extending four-set with
list $D'$.

On two comparing four-sets with list $D'-\{d\}$, the same
small index forces $d$ in that column on both sides. If
column two is intact on either side a second small index
gives a contradiction as before. Otherwise take a shared
name at the side guaranteed to have one. It cannot lie outside $D'$
by disjointness of the $U_i$. It must therefore be $d$.
But its occurrence in column two contradicts the forced
occurrence at a different index on the other side.

This proves the two distinctions needed for the signs.
The [tie calculation](missing-pair.md#passing-to-the-boundary)
and [replacement in three columns](nine-centers.md#replacement-in-three-columns)
use just the three intact $V_i$ and their corresponding
$K_i$, along with the retained complementary pairs of
marks. Thus the missing $K_2(Q)$ makes no change there.
The singleton bounds from sites through all four marks
are intact. We obtain the same matrix of boundary errors.

## Choosing the last cell

Choose a nonzero $t_{ub}=t_{bu}$ with both points inside
$Q$ or both outside, as in the
[one-pair proof](two-omissions.md#choosing-a-coefficient).
This gives a nonbounding cell with pair $E$ through $u$
opposite $b$ and a further pair $J$ through $b$ avoiding
$u$, with common list $D$ of size $p+2$. Neither pair is
$Q$. With no omitted $K_2$, any nonzero entry works.

Use [the last comparison](nine-centers.md#a-cut-before-the-final-comparison)
for this cell. The two varying four-sets $Y,Y'$ contain
$b$ and are distinct, so one of them has **all** columns
intact. All four of those columns meet $D$ by $E$.
Consequently if the varying name $c$ is in the first
column at the fixed four-set, every available $K_i$ on
pairs of the triple $A$ contains $D$, just as in
[the triangle missing one edge](two-omissions.md#a-triangle-missing-one-edge).

Use the paths there. If $Q$ is an edge of $A$, prescribe
$b,u,t$ with $J=\{b,t\}$ and the edge $Q$, joining the
paths if $t\in Q$. Otherwise take the usual
[path of four or five points](four-marks.md#a-triangle-and-a-further-pair).
Thus there are at most four prescribed ordinary edges.
Every exceptional four-set can be made unstable. Use
the [linear forest lemma](five.md#a-general-cycle-lemma)
in any order on these four-sets. Each cut has at most
four crossing edges, since edges prescribed inside earlier
four-sets cannot cross it. This is below six, as required.

Finish with $1,2$ consecutive and $3,4$ consecutive.
Every omission is unstable. The Schrijver contradiction
proves (3) of the
[original comparison](four-marks.md#a-triple-opposite-a-pair).
For (5) use the two columns three and four on $Y_0$ and
columns one and three on $X_0$ as in the shortened-column
proof. All these $K_i$ are intact at every pair. The final
[removal of signs](four-marks.md#removing-the-signs-from-two-triples)
uses $K_1$ and can use column three to detect the missing
name. This fills the chosen cell, proving the theorem.
