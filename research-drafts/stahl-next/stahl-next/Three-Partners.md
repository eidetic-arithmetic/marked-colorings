# The remaining case with three inactive partners

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Reduction to repetitions of a single color

Use six-set coverage and the two hypotheses on active misses in
[the two-partner theorem](Twin-Witnesses.md#ninety-through-two-inactive-partners).
Suppose **every inactive miss has at most three inactive
partners**. Consider [aligned pairs](Twin-Witnesses.md#witnesses-at-one-edge)
of such misses. A point of one side is good when replacing it
by either unused point gives a colored site.

**If each aligned pair has at least four good points on each
side, there are at least 90 misses.** In particular there are
at least 90 if the omitted pairs for the inactive partners of
a given inactive miss never have a common endpoint on three
distinct pairs. Indeed [three good points](Triple-Witnesses.md#when-two-points-repeat-the-same-color)
on one side force exactly such a triple of omitted pairs
at the other side. Fewer good points are impossible.

More generally, below 90 the following configuration is necessary.
There is a partition into $X,D,K,\{j\}$ of sizes $3,5,3,1$,
and $D$ has the three inactive partners
$$
                        C_a=X\cup(K-a),\qquad a\in K .
$$
All three pairs $C_a,D$ are aligned with tips $j,a$ in color
order $2,3$ after naming the colors. At least one has a bad
point $y\in D$. In **every** such pair all bad points of
$D$ repeat color 3, giving inactive partners $D-y+a$ of $C_a$.
Indeed once the four-good-point theorem is proved we can apply
[the triple description](Triple-Witnesses.md#when-two-points-repeat-the-same-color),
its [91 bound](Triple-Witnesses.md#one-side-has-five-good-points)
and the [different-color exclusion](Triple-Witnesses.md#when-the-second-side-has-a-different-repetition).

## What changes at degree three

Assume throughout the proof of the theorem that all aligned
pairs have at least four good points on each side. A bad point
$r$ of $C$ in an aligned pair $C,D$ with tips $j,k$ admits
a repetition, by [witness propagation](Witness-Propagation.md#a-missing-witness-forces-another-distinguished-edge).
For example a repetition of color 3 means that $C-r+k$ is
an inactive partner of $D$ and the new pair is aligned with
tips $j,r$. We use the same convention when these properties
are already known. Each new pair used below has witnesses
with the matching colors by the cited proof.

The other partner supplied by a repetition need not be
unique under our present bound. Still, when two partners of
one vertex differ by exchanging one point and the two edges
are aligned, the differing point is bad on each side, leaving
the other four good. Thus [the exchange rules](Twin-Witnesses.md#one-and-two-exchanges)
and [the five-point count](Twin-Witnesses.md#one-side-with-five-good-points)
apply just as stated. In that count the bound of one bad
point applies also at unselected cells because the exchanged
pair is aligned.

It remains to consider two four-point sides as in
[the array argument](Twin-Witnesses.md#two-sides-with-four-good-points).
We will show that any such aligned pair forces at least 90
misses. As before this excludes a failed crossing below 90,
which suffices by the [closed-transition proof](Witnessed-Exchanges.md#a-sharp-bound-allowing-arbitrary-inactive-palettes).

## Five bases with a common middle array

Here is the part of the count independent of the colors of
the repeated points. Suppose we have five distinct bases
$$
 C=X+r,\quad P=X+k,\quad D=Y+t,\quad Q=Y+q,\quad R=Y+s,
$$
with $|X|=|Y|=4$ and $r,k,t$ distinct, all tips outside
$X\cup Y$. Require the four aligned pairs
$$
                        (C,D),\quad (P,D),\quad (C,Q),\quad (P,R),
$$
all using colors 2 and 3 for the two tips, with the ordinary
points $X,Y$ good for the first two pairs. For the last two
pairs all of $Y$ is good, since $Q,R$ each differ from $D$
in the last point. Denote the possible bad subsets of $X$
for $C,Q$ and $P,R$ by $B_Q,B_R$, each of size at most one.

The [complementary rectangles](Twin-Witnesses.md#the-rectangles-give-fifty-four-misses)
give **54** misses using just $C,P,D$. Indeed on each rectangle
the site from $D$ is restricted to color 1 by the first two
pairs. For the site from $C$, use a row outside $B_Q$, when
both $C,D$ and $C,Q$ participate in the cell. At unselected
cells their exchanged partners differ in just one point,
so every other point is good. Selected cells use persistence.
The same argument with $B_R$ works for $P$. This gives the
three disjoint pairs per complementary pair of rectangles
regardless of the identities of $q,s$.

If $B_Q\cap B_R=\varnothing$, every cell admits two pairs
with no shared site. Thus the five bases and sixteen cells
together with the rectangles give at least $5+32+54=91$.

## Opposite repetitions

Use $C=X+r$, $D=Y+t$ and tips $j,k$. Suppose the repetitions
on the two sides are of different colors, giving $P=X+k$
and $Q=Y+j$ with $P,D$ and $C,Q$ aligned, with tips $j,r$
and $t,k$ respectively. In $P,D$ the point $t$ of $D$
is bad since $D-t+j=Q$.

* If repetition there gives the aligned pair $P,Q$,
  the [complete four-base count](Twin-Witnesses.md#different-repeated-colors)
  gives 108. Each pair has $X,Y$ good and the same is true
  for the ordinary points left after any unselected exchange.
* Otherwise repetition gives $R=Y+r$ with $P,R$ aligned.
  We have the five bases just considered, with $B_Q$ empty
  since $C-r+k=P$ is missed. Thus the bound is 91.

## Equal repetitions

Now suppose the repetitions give $P=X+k$ and $Q=Y+k$.
As in the [equal-color case](Twin-Witnesses.md#the-same-repeated-color)
take $Y+r$ not of color 3, by interchanging the sides if
necessary. Thus $t$ in $D$ is bad in the pair $P,D$ with
tips $j,r$. If its repetition gives $Y+j$, then in this
pair we have opposite repetitions. Indeed in $P$ replacing
$k$ by $r$ gives $C$, already aligned with $D$ with tips
$j,k$. Apply the preceding section.

In the remaining case $R=Y+r$ is aligned with $P$, with tips
$j,t$. Use the five bases above. It remains only to consider
$B_Q=B_R=\{x_0\}$. The
[last cell argument](Twin-Witnesses.md#the-remaining-cells)
still applies, with one modification. The further misses
$$
                 G=X-x_0+r+t,\qquad G'=X-x_0+k+t
$$
are both inactive. Indeed each comes from the only missed
replacement at $x_0$ in $C,Q$ or $P,R$ respectively, since
the replacement by $j$ is colored. The repetition rule therefore
uses it. In the cited argument the count at 89 forces
$Y+x_0$ of color 1 and $Y+j$ missed. Now $Y+j$ is disjoint
from **all four** of $C,P,G,G'$. It must therefore be active
even with three inactive partners allowed. Its extensions
by $k,x_0$ show 2 and 1 respectively, contradicting the
blank pair $k,x_0$ from $G$ exactly as before.

This proves the theorem.
