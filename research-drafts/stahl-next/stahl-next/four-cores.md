# The graph of obstructions on a common core

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Designate four points of nonnegative integer weights of total $W$
among $m+4$ points, with $m\ge10$ and $p=m-8$. Suppose $p+3+W$
names supply $1+e(S)$ on five-sets, disjoint sites receiving
disjoint palettes. Choose one name per ordinary five-set and write
$O$ for the set of names chosen. A core is the intersection of
all ordinary sites with the same chosen name.

Then $|O|=p+3$ or $p+4$, the latter only at $m=10,11$.
There are **two disjoint groups of at least three ordinary points
each** with the following property. In each group the names lost
by deleting a single point are the same throughout the group.
These lost names form a set of size $|O|-(p+2)$, and the two
groups lose disjoint sets of names.

In each group join two points if deleting them together loses
just the same names. The graph contains a **three-edge star or a
cycle**. In particular on three points it is a triangle.

In fact, choose any one of the four marks as first. Keep exactly
the demand on marked sites. Both groups can be found even if we
keep an edge $E$ only when some ordinary four-set $X\supset E$
has the following property. At each of the other three marks $j$,
the site $X+j$ avoids **all** the ordinary names remaining after
deleting $E$. In particular $X$ meets every edge in its own group.

## The remaining boundaries

Let $P(A)$ denote the names on ordinary sites avoiding $A$.
We have $|P(A)|\le p+2$ for nonempty $A$ by the demand on all
marks with a single point. The bounds on $|O|$ follow from
[restoring real names](four-palettes.md#theorem) and
[palette growth](palette-growth.md#theorem).

Use the signed chains of [the four-mark proof](four-signs.md#filling-the-signed-faces),
including [local replacement at two pairs](four-palettes.md#local-replacement-at-two-pairs).
Choose any distinguished list of $p+2$ names for the two
[comparison orders](four-palettes.md#a-distinguished-list).
We do **not** suppose that list is unique.

All cells of total size at least three can be filled, with the
possible exceptions $(E,\{b\})$ and their reverses, where
$$
    |E|=2,\qquad P(E)=P(\{b\})=D,\qquad |D|=p+2
$$
and $D$ differs from the distinguished list. For any such pair
all three singleton deletions leave $D$. There is no $\delta$.
A nonbounding required cycle has to be the unique nonzero top
cycle $Z_D$ on $D$ and the three symbols $\alpha,\beta,\gamma$.
Indeed the dimension of the required cycle is $p+4$, and
this is the sphere on $p+5$ symbols. In that case set the cell
image to zero and record $x(E,b)=1$, using the same convention
for the reversed cell. Otherwise put $x(E,b)=0$. All coefficients
are modulo two.

If $x(E,b)=1$, both signs of $\gamma$ occur. Either
[rule for its introduction](four-signs.md#signs-at-two-triples)
requires an extension with a fixed four-set $X\supset E$ and
opposite variation, of common ordinary list $C\subset D$ of
size $p$. In the rule with a triple and a pair the triple
necessarily extends $E$, since a pair with list of size $p+1$
cannot be $E$. By [(3)](four-signs.md#detecting-a-change)
the three columns at $X$ other than the first avoid
$K_1(E)\setminus C$. They also avoid $C$. This proves the
claimed avoidance since $K_1(E)\supseteq D$. Any pair with
list $D$ disjoint from $X$ would force all four columns to
use $D$, proving the last assertion about $X$.

## Two kinds of boundary at size two

For distinct points $i,j$ with singleton lists $D$ define
$$
                    t_{ij}=\sum_{k\ne i,j} x(\{i,k\},j).
$$
Then $t_{ij}=t_{ji}$. In fact the allowed complex at
$(\{i\},\{j\})$ has no $\delta$, since either singleton would
stay fixed with list too large. Its dimension is at most $p+4$.
Thus the cell images at all immediate enlargements are zero,
having dimension $p+5$. Summing their boundary equations cancels
the images of second enlargements in pairs, leaving
$(t_{ij}+t_{ji})Z_D=0$. Moreover $\sum_i t_{ij}=0$ since each
edge opposite $j$ is counted twice. Set $t_{ij}=0$ on the
other pairs. The boundary equation can now be satisfied on all
cells with two singleton sides, by the original dimension check.

At $(E,\varnothing)$ the larger complex allows positive names
in $O\setminus D$. We have to account for this difference.
If $P(E)=D$ has size $p+2$, choose once per list a name
$z_D\in O\setminus D$. Add to the required boundary the
correction
$$
        \left(\sum_b x(E,b)\right)\,\big((+z_D)*Z_D\big)
$$
where the star denotes coning. Do the reversed operation on the
opposite cell. If the coefficient is one, the cone is permitted
there since all signs in $Z_D$ descend from an obstruction.
Now the corrected boundary is a cycle and the complex a cone.
At all other pairs opposite the empty set use zero correction.

The corrections cancel in the boundary calculation at each
$(\{i\},\varnothing)$, as the only possible list is
$D=P(\{i\})$ and the total coefficient is $\sum_j t_{ij}=0$.
These last cells admit fillings since their ordinary lists differ.
This accounts for every error, including those on faces whose
signs do not alternate.

## The parity retained by each group

Use the [alternating-word count](rainbow-pairs.md#counting-interlacing-pairs)
on these cell images, in any order of the points. The corrections
at pairs opposite the empty set do not enter the count, since
their signs agree. Each obstruction on three points contributes
one if its singleton lies between the other two points. It
contributes zero otherwise.

The initial count is one and the final count is zero. For
$|O|=p+3$ this follows from the number of symbols. We check
the case $|O|=p+4$ below. Thus the total contribution is odd.
For a fixed $D$ the contribution is
$$
      \sum_{i<j} t_{ij}.
$$
Indeed an edge opposite $j$ contributes once per endpoint
before $j$. By symmetry this parity is independent of the order.

Take a list giving odd parity. The group of points with singleton
list $D$ has at least three members, since a contributing
triple lies in the group. All are in the core of every name in
$O\setminus D$. The graph on the pairs $E$ with any $x(E,b)=1$
cannot be a union of disjoint paths. Otherwise order each path
consecutively to make the contribution zero. This gives the star
or cycle. Repeat the argument taking this output $D$ as the
distinguished list. The second group differs from the first,
so the groups are disjoint. Their lost names are disjoint too,
since otherwise a single core would have size at least six.

## When the number of symbols equals the order

Suppose $|O|=p+4$, so $m=10$ or $11$. There is at most one
point $b$ with $|P(\{b\})|\le p+1$.
Indeed every point belongs to at least two cores. At eleven
points even one such $b$ leaves a core deficit of at most
$5\cdot7-23=12$, excluded by
[the small table argument](four-signs.md#total-number-of-symbols).
At ten points one such $b$ leaves at most nine units of deficit.
As in that count the only possible core sizes are
$0,1,5,5,5,5$, giving exactly 21 incidences.

Without such a point no $\delta$ occurs and we are done.
Otherwise every $\delta$ is introduced pointing away from the
same singleton $b$. Choose $z\in O\setminus P(\{b\})$.
Consider the target facet using $-\delta$, negative $z$ and
all other ordinary names positive, with arbitrary signs on the
three remaining symbols. It cannot occur at any
$(\{i\},\varnothing)$, since $-\delta$ requires $i=b$ where
negative $z$ is unavailable. The opposite facet cannot occur
either, since every such cell lacks at least two negative ordinary
names. Use this pair as the two alternating facets by independently
reversing signs of target symbols before applying the word count.
These reversals commute with the antipodal map and preserve each
error cycle $Z_D$. This proves the required final count of zero.
