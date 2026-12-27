# Four marks with two complementary pairs omitted

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $m+4$ points, $m\ge10$, distinguish four points $1,2,3,4$
of nonnegative integral weights $w_i$ of sum $W$. **Omit every
five-set whose intersection with the distinguished points is
exactly $\{1,2\}$ or exactly $\{3,4\}$.** With demand $1+e(S)$ at all other
five-sets the price in intersecting families is still
$$
                              m-4+W .
$$

The usual coloring with stars gives the upper bound. We prove
the lower bound by keeping just **four entries of each tuple**
in the [four-mark proof](four-marks.md#theorem). They are the
entries across the partition $12\mid34$. They suffice both to
orient the comparisons and to finish the proof.

## Four entries distinguish the two triples

Suppose $p+3+W$ names suffice, $p=m-8$. Choose the ordinary
coloring and use [the palettes](four-signs.md#palettes) as
usual. Only $M_{12}(A)$ and $M_{34}(A)$ are missing.
At two four-sets $X,Y$ with the same ordinary list of size $p$
compare columns **$1,3,4$** in this order to give $\alpha$.
If these columns agreed, the three entries would be disjoint
from one another and from column two at $X$. This requires
$W+4$ names where only $W+3$ exist. The union bounds for
columns $1,j$ with $j=3,4$ are intact, using their complementary
marks. This gives [detection in column one](four-signs.md#detecting-a-change)
since we need constancy only in these two further columns when
the first columns agree. We have (2) there and both parts of
(3) for $j=3,4$. The avoidance in (3) at the fixed side also
holds for $j=2$ by disjointness alone. The comparison of the
constant $K_1$ lists at two triples uses just $j=3$.

Consider disjoint ordinary triples $A,B$ with
$P(A)=P(B)=D'$ of size $p+1$. In place of the full tuple use
$$
               (M_{13},M_{14},M_{23},M_{24}).
$$
Each of these four entries determines its opposite complementary
entry, since they partition the names outside $D'$. Thus one
tuple determines the other.

**If both signs of $\alpha$ are available then the two tuples
differ.** For suppose they agree. Write $U_i$ for the intersection
of the two retained entries containing $i$. The four $U_i$
are pairwise disjoint. For any two distinct indices we can put
them in opposite edges of one of the two perfect matchings
$13,24$ or $14,23$, and those entries are complementary.
Moreover for each retained pair $ij$,
$$
            |U_i|+|U_j|\le |M_{ij}|=1+w_i+w_j .
$$
Consequently the indices with $|U_i|\ge1+w_i$ lie in a single
part of $12\mid34$. At least two indices have $|U_i|\le w_i$.

For $X$ extending $A$ and missing $B$ we have
$V_i(X)\setminus D'\subseteq U_i$ by the two complementary
entries at $B$. The same holds on exchanging sides. Thus
no such four-set can have list $D'$. In an $\alpha$ comparison
of two four-sets with common list $D'-\{d\}$, each of the two
small indices forces $d$ in its column on **both** sides.
This violates disjointness across distinct indices. There is
no source of either sign, proving the assertion.

## Passing to the boundary

At two triples with list $D'$ as above compare the four-entry
tuples by a fixed total order for that list. The sign of $\beta$
is therefore constant on keeping one triple fixed, as required
at [a triple opposite a pair](four-signs.md#a-triple-and-a-pair).
For the tie calculation there take only $j=3,4$ in (4).
The four-set opposite a triple is impossible already by
$S,L_3\subseteq M_{13}(A)$ with sizes too large. On two
four-sets with list $D'-\{c\}$, on each side either the first
column contains $c$ or **both** columns three and four contain
$c$, by the two intact inclusions into $M_{1j}$. Disjointness
forces $c$ in column one alone on both sides. Thus columns
three and four are fixed, and the first columns without $c$
are fixed by the formula there with $j=3$. This suffices for
constancy of the comparison in our three columns.

Thus the [small-list fillings](four-signs.md#filling-the-signed-faces)
and [replacement by real names](four-palettes.md#local-replacement-at-two-pairs)
apply. For the size bound at two triples before and after
replacement use the split $13,24$. A name added in replacement
occurs in all four columns on the opposite four-set, so still
avoids each actual palette in this split. The other size-six
test uses a column and its complementary three marks. The
remaining uses of the two-triple comparison need only the
constancy just proved. As usual we obtain the
[ordinary palette bounds and boundary errors](four-cores.md#the-remaining-boundaries).

## The last order

Use the [final comparison orders](four-marks.md#comparison-orders),
now testing absence from
$$
                          H(A)=M_{13}(A)\cap M_{14}(A)
$$
and breaking remaining ties by the four-entry tuples. In
[the triangle and further pair](four-marks.md#a-triangle-and-a-further-pair)
complete the prescribed ordinary path with $1,2$ consecutive
and $3,4$ consecutive.
This makes every omitted site unstable. The argument through
(4) of [the triple opposite a pair](four-marks.md#a-triple-opposite-a-pair)
is unchanged. In particular $R\subseteq H(B)$ uses just the
two retained entries involving $1$.

For (5) suppose $a\in H(A)$. At the second possible source
$X_0,Y_0$ of $\alpha$ there, every column $j\ne1$ at $Y_0$
avoids $a$. Compare with $M_{1k}(A)$ using
$k\in\{3,4\}\setminus\{j\}$. Thus all three columns contain
$d$ as before. In either source $V_1(X_0)=L$ and
$V_3(X_0)=L_3$. The two retained complementary comparisons
give $L\subseteq H(A)$, and $L_3\subseteq M_{13}(A)$.
By (2) the disjoint $R,L_3$ together are too large for
$M_{13}(A)$. Hence $R\not\subseteq H(A)$, establishing (5)
with the smaller intersection. The ordering proof now goes
through, and [removing the signs from two triples](four-marks.md#removing-the-signs-from-two-triples)
uses just the first-column variation and the $K_i$. This fills
all the required cells, the same contradiction as for four marks.

## Eight positive points

In a minimum-mass first failure at $n\ge16$ with eight positive
points, **at most three unit marks center Hilton–Milner classes**.
Indeed if four do, [the two-block theorem](two-blocks.md#theorem)
puts them in a common six-point block. Erase these four classes
and their four units. The only possible losses are at the four
exceptions, each consisting of three erased centers and the
same two remaining marks. Even omitting every site with exactly
those two marks, the theorem requires one name more than remains.
