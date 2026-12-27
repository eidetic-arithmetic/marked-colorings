# Eliminating ordinary points from symmetric sphere parity

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Work over $\mathbb F_2$ on any finite set $U$ with at least
$2r$ points, $r\ge2$. A chain is a collection of unordered
pairs of disjoint $r$-sets, added by symmetric difference.
Suppose every pair of disjoint $(r-1)$-sets occurs on opposite
sides **evenly**.

Fix **any** $2r$ points $B$. Every such chain is a sum of

* stars consisting of the $r+1$ pairs of a fixed $r$-set
  with the $r$-subsets of a disjoint $(r+1)$-set,
* a unique bit times the collection $M_B$ of all complementary
  splits of $B$ into two $r$-sets.

Each star and $M_B$ obey the evenness condition. In a star
an opposite $(r-1)$-set extends twice, and in $M_B$ there
are two ways to distribute the last two points.

At $r=4$ for a [symmetric collection](sphere-nine.md#theorem)
the unique bit is **exactly its sphere contribution**, on
arbitrarily many ordinary points. Thus an odd contribution
can be tested against any weights vanishing in sum on stars
and totaling one on $M_B$. The intermediate pairs used to
eliminate points need not be rainbow.

## An ordered calculation

Let $C_{a,b}$ have basis ordered disjoint sets of sizes $a,b$,
allowing the empty set. Let $d,e$ sum the deletions on the
first and second side respectively. A deletion from the
empty set gives zero. Thus $d^2=e^2=0$ and $de=ed$.
For a fixed second side, the complex in the first coordinate
is the augmented simplex on the remaining points. If there
is a remaining point it is exact, by coning to that point.
The same holds with sides reversed.

Suppose $a,b\ge1$ and the ground has at least $a+b+1$
points. Then
$$
 \ker(de:C_{a,b}\longrightarrow C_{a-1,b-1})
             =dC_{a+1,b}+eC_{a,b+1}.
$$
Indeed put $z_0=z$ in this kernel. Successively choose
$z_i\in C_{a-i,b+i}$ with $e z_i=d z_{i-1}$ for $1\le i\le a$.
At each stage the right side is an $e$-cycle, first by hypothesis
and then by commutation. Now $d z_a=0$. Set $t_{a+1}=0$ and
work backwards choosing $d t_i=z_i+e t_{i+1}$ through $i=0$.
These right sides are $d$-cycles since $d z_i=e z_{i+1}$
for $i<a$. Exactness applies even at the last empty first
side since the ground has more than $a+b$ points. This
gives $z=d t_0+e t_1$ as required.

## Removing a point

Choose $v$ outside $B$. In every pair involving $v$ put its
side first and strip off $v$. The resulting ordered chain
in $C_{r-1,r}$ on $U-v$ is killed by $de$, by the evenness
condition at pairs having $v$ in the first prescribed set.
The ground has at least $2r$ points. Apply the ordered calculation.

Each $e$-boundary lifts to a star with $v$ on its fixed side.
Each $d$-boundary lifts to a star with $v$ in the varying
side's $(r+1)$-set. The latter has just one additional term
missing $v$. Adding these stars therefore removes every
occurrence of $v$, preserving evenness. Repeat down to $B$.
There each exchange of a point across a split preserves its
coefficient because there are only two completions. The
exchange graph is connected, so what remains is zero or $M_B$.

To see uniqueness, count pairs alternating in any linear order.
A star contributes zero. The $r+1$ points opposite the fixed
side must meet all $r$ cyclic gaps for any alternation to
occur, and then exactly two choices work. Exactly one
complementary split alternates. Thus **every order gives the
same bit**. At $r=4$ the symmetric triple formula gives
zero on stars and one on $M_B$ by
[the orientation calculation](sphere-nine.md#identifying-the-constant).
That calculation uses only the nine points of each star or
the eight points of the split, regardless of the ambient order.

## A geometric test in dimension five

At $r=4$ place the ordinary points in general affine position
in $\mathbb R^5$. At a pair $X,Y$ count modulo two the
triangles of $Y$ whose convex hull meets the solid tetrahedron
on $X$. This is the mod-two linking number of their two
tetrahedral boundaries. It is symmetric since the intersection
of two solid tetrahedra is empty or a segment whose two ends
lie in boundary faces, and general position excludes lower
faces. It vanishes in sum on each star by counting each
triangle twice on the varying side.

Its sum on $M_B$ is one. To see this directly choose a vertex
$x\in B$ and take $X$ containing $x$. Each seven-point subset
of $B$ containing $x$ contributes once precisely if its unique
affine dependence has sign parts of sizes four and three with
$x$ in the four. Indeed the common point is given by normalizing
the two sides of this dependence. The dependence space of
the eight points is two-dimensional. On its unit circle the
eight coordinate zero lines give distinct antipodal pairs
by general position. Traverse the open semicircle with
$x$ positive. Its seven crossings each flip one other sign.
Count crossings of the number of positive coordinates between
four and five. These are exactly the required $4+3$ splits.
If there are $j$ other positives at the start, there are
$7-j$ at the end. The counts $1+j$ and $8-j$ are on opposite
sides of the threshold, proving odd parity.

Thus **every** such placement links an odd number of pairs
in a symmetric odd collection. To rule out that contribution
it would suffice to find one placement with all permitted
pairs unlinked. The [mixed trace restrictions](sphere-nine.md#mixed-traces-of-different-names)
alone do not supply such a placement. For asymmetric collections
the ordered calculation cannot be invoked at a point incident
to an odd triple-pair count.
