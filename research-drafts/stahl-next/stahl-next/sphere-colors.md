# Four colors on the triples of a rainbow pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sufficient condition for zero parity

Fix one three-name list $C$ in the
[parity formula on triples](sphere-parity.md#the-directed-coefficient).
One may also use any subcollection of the rainbow pairs for $C$
in which the number of extensions of $(X,E)$ is even whenever
$E$ is a triple with full list. This is the only cancellation
needed in the [proof of the formula](sphere-parity.md#proof-of-the-first-identity).

Suppose **each disjoint pair of triples has an even number
of extensions** to pairs of four-sets in the collection, with
the first triple on one side and the second on the other.
This says $s=0$ and is independent of orientations.

Color the triples in the four-sets of the collection with
four colors $1,2,3,4$. Write $S(X)$ for the set of colors on
the four triples of $X$. Assume that

* $S(X),S(Y)$ are disjoint at each pair of the collection,
* for each ordinary pair $G$, the union of $S(Y)$ over
  collection members with $G\subset X$ and opposite side $Y$
  has size at most three, considering either order.

Then **the sum of the sphere coefficients $z$ in the collection
is zero**. The colors need not be names from any of the
palettes. In particular three colors with just the first rule
suffice.

### Proof

When the two sides have color sets $\{1,3\},\{2,4\}$, orient
the member with $\{1,3\}$ first. Orient the rest arbitrarily.
Form $r$ by [summing the oriented extensions](sphere-parity.md#the-directed-coefficient).
It is symmetric by hypothesis. Put $t(D,E)=1$ if the color
of $D$ is less than that of $E$, and zero otherwise.

By [the parity formula](sphere-parity.md#a-cochain-on-the-octahedron)
our sum equals
$$
      \sum_{D,E} r(D,E)t(D,E) A_6(D,E).
$$
Indeed we have picked one order for each unordered pair of
triples that contributes. Let $u(G,F)$ indicate four points
alternating from $G$, where $G,F$ are ordinary pairs. Then
$$
       A_6(D,E)=\sum_{F\subset E} A_5(D,F)
               =\sum_{G\subset D,\ F\subset E}u(G,F)
$$
by [two end deletions](pair-parity.md#preferences-and-the-size-five-chains).
It suffices to prove zero for the coefficient of each $u(G,F)$,
namely
$$
            q(G,F)=\sum_{D\supset G,\ E\supset F}r(D,E)t(D,E).
$$
This is symmetric since $t(D,E)+t(E,D)=1$ on the support
of $r$, and $r$ is a cycle in each argument.

Now expand $r$ using the orientations. At one $(X,Y)$ with
$G\subset X,F\subset Y$ there are two triples on each side
in this sum. We compare each of the first two colors against
each of the last two. This gives odd parity only if the two
colors on each side are distinct and the four colors interlace
in their order. Indeed the count is the number of comparisons
in the [four-point test](crossing-pairs.md#a-three-color-test-at-two-points).
Since the two entire color sets are disjoint, they have to be
$\{1,3\},\{2,4\}$ in that order by the orientation rule.

Thus $q(G,F)=1$ forces both colors $2,4$ opposite $G$.
By symmetry $q(F,G)=1$ forces both $1,3$ opposite $G$ as
well. This violates the second rule and proves the theorem.

## A source of distinct colors

For the [five-mark problem](five-squares.md#theorem), consider
any disjoint ordinary four-sets $X,Y$ using only $W+4$ names
$N$ at sites with one, two or three marks. At a marked pair
$I=ij$ put $d_I=w_i+w_j+1$ and
$$
            U_I(X)=\bigcup_{D\subset X,\ |D|=3} M_I(D),
$$
where $M_I(D)$ is the palette at $D+I$. Define $U_I(Y)$
the same way. Then
$$
            |U_I(X)\cap U_I(Y)|<d_I
                         \qquad\text{for some }I.              \tag{1}
$$
In particular the tuples $M(D)$ of triples on opposite
sides are distinct. This gives the first rule with possibly
many colors. For a fixed column $I$, putting the names in any
order and taking the first name of $M_I(D)$ gives **at most
three colors opposite any pair**, since these entries all lie
in the complement in $N$ of the site on that pair with the
other three marks. Its size is $d_I+2$, so the least element
of any $d_I$-subset is one of its first three. The two observations
by themselves do not give a single coloring as in the theorem.

### Proof of (1)

Otherwise select $d_I$ names $P_I$ from every intersection.
For disjoint marked pairs $I,J$, $P_I$ and $P_J$ are
disjoint by taking the first on $X$ and the second on $Y$.
Thus for each name $z$ the pairs $I$ with $z\in P_I$ form
an intersecting graph on the marks.

If its graph is nonempty, a name can occur on $X+i$ or
$Y+i$ only at a mark $i$ common to every edge, by comparison
with the opposite triples. Thus the name occurs at most twice
among these ten one-mark sites. Indeed there are at most two
common marks and if it occurs on both sides only one mark
can be used. The demand on these sites is $2W+10>2|N|$.
Consequently some name $z_0$ has empty graph.

Now the $P_I$ use only $W+3$ names. By the
[count for a single tuple](five-majority.md#taking-a-majority)
there is a triangle of marks such that at each of its points
$i$ just $w_i$ of these $W+3$ names are absent from all
entries on pairs avoiding $i$. This also follows by putting
the same tuple $P$ at every vertex of a three-cycle in that
theorem. Thus $X+i$ and $Y+i$ must both use $z_0$ for all
three triangle points. Two distinct points give disjoint sites
with a common name. This proves (1).
