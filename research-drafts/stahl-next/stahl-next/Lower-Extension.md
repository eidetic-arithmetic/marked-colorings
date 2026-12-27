# Four extensions at sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) on sixteen
points, **some class has size at most 829**. Enlarge all families
to maximality. For each family $F$ put
$$
 A(F)=\{X\in\tbinom V4:\text{ at least four }X+y\text{ belong to }F\}.
$$
The following stronger condition holds. Approximate each $A(F)$ by an arbitrary intersecting
family $I_F$ of four-sets. Then
$$
                    \sum_F |A(F)\setminus I_F|\ge126.        \tag{1}
$$
The same conclusion holds without maximality or size conditions if
the $A(F)$ give each four-set demand $1+e(X)$ and the palette size
is $7+W$.

Indeed at a four-set $X$ with $c(X)>e(X)$ the demand is supplied by
families containing every extension. At equality use
[the deficient-set theorem](Lower-Deficient.md#theorem), which gives
an additional family with four or five extensions. Now apply
[the rank-four loss bound](Multiple-Loss.md#theorem) to the $I_F$.

## Approximating one family

For every intersecting family of size $f\ge830$ on sixteen points
we can arrange
$$
                     |A(F)\setminus I_F|\le12              \tag{2}
$$
using just a star or a triangle at rank four. A triangle takes the
four-sets using at least two points of a fixed triple.

Let $x$ have maximum degree in $F$ and let $G$ be the $g$ members
missing $x$. The [size-gap proof](Lower-Five.md#the-size-gap)
gives $g\le287$ and, for $g\ge23$, two points each present in at
least $g-1$ members of $G$. The same shadow test excludes
$68\le g\le178$.

When $g\ge179$ use the two frequent points and $x$ for a triangle.
At least 177 members of $G$ contain both frequent points. Two
members through $x$ missing both would exclude at least
$K(2,9,3)=112$ of the 286 possible exceptions through that pair.
Thus at most three members lie outside the triangle. Two such
members would already exclude at least 112 triangle members,
as in [the triangle count](Lower-Paid.md#two-more-size-tests),
giving $f\le936-112+3<830$. One outlier cannot give four
extensions of a four-set outside the rank-four triangle.

Suppose $g\le67$. Use the rank-four star at $x$. On the other
fifteen points consider the collection $H$ of four-sets with at least
three extensions in $G$, so $A(F)\setminus I_F\subseteq H$. Let $D$
count four-sets $R$ on these fifteen points with $R+x\notin F$.
We have
$$
                       D\le535+g .
$$
**For each $X\in H$, all but at most eight four-sets $R$ disjoint
from $X$ contribute to $D$.** In fact any $R+x$ in $F$ with
$R\cap X=\varnothing$ forces $R$ to contain the three distinct
extension points of $X$, leaving at most eight choices.

### At most 38 exceptions

Here $D\le573$. Two members $X,Y$ of $H$ meeting in at most one point
would give
$D\ge 2\binom{11}4-\binom84-16=574$.
If every two meet in at least three points then $|H|\le12$.
Indeed the family lies in the extensions of a triple or inside a
five-set. To see this, fix two distinct members and note that any
further member avoiding their common triple must lie inside their
union, which then excludes any member reaching outside the union.

Otherwise fix $X,Y$ meeting in two points. A third member $Z$ using
any point outside $X\cup Y$ gives at least 64 four-sets avoiding
$Z$ and meeting both $X,Y$. Indeed $X\setminus Z,Y\setminus Z$
are nonempty and their union has size at least three. If disjoint
use one point of the smaller part and either of two in the larger,
giving at least $\binom{10}3-\binom83=64$ choices. If they intersect,
a shared point suffices. Thus
$$
              D\ge 2\binom{11}4-\binom94+64-24=574,
$$
a contradiction. So $H$ lies on six points. If $|H|\ge13$ the
complementary pairs there contain a perfect matching, since at most
two edges are missing. Every $R$ using at most one of these six
points avoids a corresponding member of $H$. This forces
$D\ge\binom94+6\binom93-24=606$, again impossible.

### From 39 through 67 exceptions

Here $D\le602$. Each $X\in H$ must contain both frequent points,
since missing either would allow at most two extensions in $G$.
Deleting the frequent pair from each $X$ gives a graph on thirteen
points. This graph has no three disjoint edges. Among four-sets on
the thirteen points only $2^3\cdot7+3\cdot4=68$ can meet all
three, giving $D\ge715-68-24=623$.

Nor can it contain two vertex-disjoint paths of two edges each.
To meet all four edges a four-set must take the middle vertex
or both leaves on each path. The number of choices is
$\binom{11}2+2\cdot9+1=74$, giving $D\ge715-74-32=609$.

At maximum degree at most four, remove a two-edge path if one
exists. The remaining graph has at most one edge by the two
exclusions, giving at most $3\cdot4-2+1=11$ edges overall.
If there is no such path the matching bound suffices.
At maximum degree at least five remove a vertex $v$ attaining it.
The remaining graph again has at most one edge. A path or two
disjoint edges there could be supplemented at $v$ using fresh
neighbors, contradicting one of the exclusions.

Thus thirteen or more edges require degree twelve at $v$.
The degree $b$ of $v$ in $G$ is at least $12\cdot3/2=18$, since a
member of $G$ through the frequent pair and $v$ accounts for at most
two of these twelve edges. But the
[one-point shadow bound](size-375.md#using-the-maximum-degree-twice)
$$
        \max(K(b,10,4),K(g-b,9,4))+K(g-b,9,3)\le D
$$
forces $b\ge g-1$. Then every $X\in H$ contains $v$, giving at most
twelve edges after all. This proves (2).

## All colors together

Suppose every class has size at least 830. Write $N=7+W$, so
$12\le N\le15$. Let $l$ count classes larger than 936.
These have charge $1365-f\ge209$ and at most **one** error in (2).
Indeed at most four exceptions can provide three extensions apiece
for at most one four-set, since distinct four-sets share at most
one extension. For more exceptions use the
[common four-set with one outlier](projection.md#longer-lists).
Only the common four-set can have three extensions.

At least four of the remaining classes are
[unavailable at every center](Lower-Four-Lists.md#consequences-for-short-lists-and-centers).
Let $b$ count those unavailable classes having size at least 840.
Each costs at most **two** errors. By the
[840-member test](Lower-Paid.md#two-more-size-tests) only Q or P
can apply. For Q, a four-set other than the two prescriptions
has at most two extensions among the exceptions. For P the triangle
works without error.

At least $(4-b)_+$ classes have size at most 839. The total charge
available from summing the demands, and the total errors, satisfy
$$
     429N-220l+97(4-b)_+\le5187,\qquad
     \sum_F |A(F)\setminus I_F|\le12N-11l-10b.
$$
For $N=12,13,14,15$ the latter upper bounds are at most
$122,112,102,93$ respectively, contradicting (1).

Run `python3 -B lower16_extension.py` to reproduce the shadow
comparisons and the last four maxima.
