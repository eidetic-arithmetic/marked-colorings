# Two losses on a common four-set

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $n=m+4$ points, $m\ge10$, give four marked points
$1,2,3,4$ arbitrary nonnegative integral weights $w_i$ of total
$W$. Call the remaining points ordinary. For a fixed ordinary
four-set $Q$, allow sites $Q+3,Q+4$ to receive one name less than
$1+e(S)$, keeping the usual demand everywhere else. Suppose
**one name $h$ occurs on both sites and on some ordinary site
$Q+x$**. Disjoint sites must still receive disjoint palettes.

Then at least **$n-8+W$ names** are needed.

Consequently in a saving at five marked points, a class at a
unit mark $x$ whose exceptions all extend one ordinary four-set
$Q$ must have **at least three other marked extensions**,
each tight and containing every name at $Q+x$.

Indeed if the class does not contain $Q+x$, add this site.
Apply [ordered repair](repair.md#exceptions-through-a-common-trace),
erasing the class and the unit at $x$. The survivors are tight
and contain the original names at $Q+x$, including the erased
name. Only marked extensions can survive. A single survivor is
repairable, using a point of $Q$ of weight zero. With zero
survivors use [four marks](four-marks.md#theorem). With two
survivors use the theorem here. Each other name originally at
$Q+x$ remains there and on both survivors. In each case the
lower bound for the remaining palette is one too high.

## Two reliable columns

Suppose $p+3+W$ names suffice, $p=m-8$. Trim as usual, retaining
$h$ at the three specified sites. We verify the
[four-mark proof](four-marks.md#what-remains-to-fill) with this
change to its hypotheses. In its notation only $V_3(Q),V_4(Q)$
may fall short by one. In particular all the $M_{ij},K_i$ and
the ordinary bounds are unchanged. Every four-set disjoint from
$Q$ avoids $h$ in **all** columns, by comparison with the two
sites using $h$.

Use the original orders for columns one and two, with $h$
first in column three, preferring its presence. Use any order
in column four. Here is a useful further consequence of the
ordinary choice at $Q+x$.

* If a pair $F$ avoids $Q$ and $D=P(F)$ has size $p+2$,
  then $h\in D$. Otherwise both points of $F$ are in the core
  of $h$, since either singleton already leaves at most $p+2$
  names. But only $x$ in $Q+x$ lies outside $Q$.

Thus **every** column of a four-set avoiding such a pair still
meets $D$. For other uses of a full column, columns one and two
will suffice.

## Small lists

We check [the signs](four-signs.md#a-sign-at-two-four-sets)
through list size $p+1$. At disjoint four-sets a vector at $Q$
differs from the opposite vector by $h$. The original counting
argument applies elsewhere.

At a [change of sign](four-signs.md#detecting-a-change) the two
varying first columns still differ. Otherwise they equal the fixed
first column, and the two-column bound forces equality in each
further column if both varying traces differ from $Q$. If one is
$Q$, its third column is contained in the other third column by
the same bound. Thus both have $h$ in column three and the fixed
side lacks it. Column two agrees throughout the varying side, so
the comparisons agree. This proves (2) of that proof, and the
fixed side avoids the union $H$ in every further column. We need
the intersection with $H$ on the varying side only in column two,
where the same proof applies.

At [two triples](four-signs.md#signs-at-two-triples) with equal
lists $D$ of size $p+1$, suppose the tuples coincide. For a
four-set $Q$ giving an $\alpha$ with list $D$, the name $h$ would
belong to both disjoint intersections $H_3,H_4$. For two
four-sets of common list $D-\{d\}$ with one equal to $Q$,
the same argument forces $h=d$. The other side would have
to use $d$ in at least three columns, again impossible.
This verifies the tuple comparison. At two triples with list
size $p$, use just $j=2$ in the proof that the two constant
$K_1$ lists differ.

### Consistency at two pairs

In the [tie calculation](four-signs.md#a-triple-and-a-pair),
keep its $D,L_i,R_i,S$. We still have
$$
                      L_2\cap S=R_2\cap S=\varnothing .
$$
Moreover at least one of the two fixed four-sets giving this
calculation differs from $Q$. Indeed each contains its own pair
and misses the opposite one. Thus on at least one side the
disjointness holds for all $j\ne1$.

Column two already rules out an $\alpha$ extension using list
$D$. At a comparison with list $D-\{d\}$, choose a side on which
both the fixed four-set giving the disjointness and the comparing
four-set differ from $Q$. Such a side exists, since $Q$ on one
side must contain that side's pair and miss the opposite pair.
On the chosen side $d$ occurs in column one or in all three
other columns. On the other side it occurs in column one or
two. Indeed two full columns $1,j$ avoiding $d$ would have to
be their entire lists, too large together for $M_{1j}$ when
the lists are disjoint.

Thus $d$ occurs on both sides. Any two occurrences on opposite
sides must have identical column indices, since different indices
give disjoint sites. This rules out the three-column option and
forces just column one on both sides.
Column two gives the displayed formula for each first
column in that proof, so the first comparison is constant.
Column two is fixed on each side as well. If $Q$ occurs on
one side in any comparison, it cannot occur on the other side
in any comparison since it contains the first pair and avoids
the second. On the side where it occurs the list in column
three contains $h$, and every full third column on that side
equals the list. On the opposite side the full third column
is constant and lacks $h$ by the comparison against $Q$.
Thus any remaining tie breaks consistently. This proves the
same [filling rules](four-signs.md#filling-the-signed-faces).

## Large lists

For a common list of size $p+2$ the initial exclusions in
[the large-list argument](four-palettes.md#where-the-extra-name-matters)
use only the complementary pairs of marks and the split with
column one. At [two pairs](four-palettes.md#local-replacement-at-two-pairs)
every column still meets the common list $D$, by the ordinary
core observation. Hence at an $\alpha$ introduction on two
four-sets the two names outside the common $p$-list occur one
on each side, in all four columns as before.

With one side fixed, a varying side that can equal $Q$ therefore
uses $h$ in all four columns at $Q$ and at every alternative.
Its first two columns are fixed by their sizes. Column three
beats the opposite one at $h$, so no change of sign is possible.
The replacement by real names uses only their occurrence in
all four columns and the size bounds for the two complementary
pairs of marks and for the split with column one. Thus both
the replacement and its comparison apply unchanged. At the
[pair opposite a singleton](four-palettes.md#the-pair-opposite-a-singleton)
the needed column meeting $D$ can always be taken to be column
two. This gives the same bound $|O|\ge p+3$. The upper bound
and [boundary calculation](four-cores.md#two-kinds-of-boundary-at-size-two)
use the unaltered ordinary choices, so it suffices to treat (1)
of [four-marks.md](four-marks.md#what-remains-to-fill).

## The last comparison

The [triangle argument](four-marks.md#a-triangle-and-a-further-pair)
still applies. Complete the prescribed path so $Q$ contains a
consecutive pair. If it does not already, it has at least one
point outside the path. With two outside use those. With just one,
the path has five points and the three points of $Q$ on it
include both endpoints. Append the fourth at either end.
Thus no deficient site is stable.

Use the [final comparison orders](four-marks.md#comparison-orders),
keeping $h$ first in the third column. In
[the triple opposite a pair](four-marks.md#a-triple-opposite-a-pair)
retain that proof's notation. The equalities $V_j(X)=L_j$ and
$L_j\cap R=\varnothing$ in (2) are needed only for $j=2$.
To exclude $c$ from $V_1(X)$ use the normal one of $Y,Y'$,
whose columns $j\ne1$ all meet $D$. This proves (3), so the
comparison giving (4) applies.

For (5), when $X_0$ is used opposite $B$ with $P(X_0)=D'$,
take only its first two columns. In the other case with
$P(X_0)=P(Y_0)=D'-\{d\}$, every $V_j(Y_0)$ for $j\ne1$
avoids $a$ and therefore contains $d$ if full. If $Y_0=Q$,
then $h\in D$ by the pair $E$ disjoint from $Q$. It cannot
be $a$ by this avoidance, so $h=d$ and again all three columns
contain $d$. Thus $X_0$ avoids $d$ in every column.
In either case
$$
                 V_1(X_0)=L,\qquad V_2(X_0)=L_2 .
$$
For every $j\ne1$, column one alone gives $L\subseteq M_{1j}(A)$
by [the complementary pair rule](four-signs.md#palettes).
Indeed $X_0+1$ avoids $B$ extended by the two marks other than
$1,j$. Thus $L\subseteq H(A)$. Column two gives the additional
inclusion $L_2\subseteq M_{12}(A)$. Since $R,L_2$ are disjoint
and too large together for this last palette, $R\not\subset H(A)$.
This proves (5) and finishes the comparison.

Finally [removing the signs from two triples](four-marks.md#removing-the-signs-from-two-triples)
needs just column two at $Y$ to find a missing name, and uses
the same chains. This proves the theorem.
