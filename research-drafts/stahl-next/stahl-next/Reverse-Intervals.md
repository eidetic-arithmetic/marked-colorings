# A consecutive obstruction in the reverse order

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Two prescribed points](Two-Spare-Paths.md) ·
[First thresholds](Opposite-Slices.md#two-distances) ·
[Three changes](Three-Spare-Paths.md#paths-with-three-changes)

## The reverse interval theorem

Suppose a saving on $KG(2n,n-1)$ uses $W+3$ names at demand
$1+e(S)$ for nonnegative integral point weights of sum $W$.
Equalize to $s$ by adding stars. Fix any
[monotone complementary extension](Cut-Paths.md#an-integer-inequality-on-every-path)
and use its palettes $P$ on the $n$-sets. Write
$$
 z(X)=|P(X)|-sn-1,\qquad E(X,Y)=D(P(X),P(Y))-2s d(X,Y)
$$
for the offset and excess, where $D,d$ are Hamming and
Johnson distance respectively. Color by high ($z\ge1$) or
low ($z\le0$). Let $r,q$ be the first distances with
excess at least three and four.

Suppose a Johnson geodesic of length $p=n-2$ has one change
of color. Write its vertices $X_t=R\cup U_t$, with $R$ its
two common points and $B$ the two unused points. Write
$M=U_0\sqcup U_p$ and $\bar U=M\setminus U$. We orient the
geodesic from high to low. Make the **same exchanges in
reverse order**, going from $X_0$ to $X_p$ through
$R\cup\bar U_p,\ldots,R\cup\bar U_0$.

On at least **$\max(r-1,2r-6)$ consecutive internal vertices** of this
reverse order, some name on which $X_0,X_p$ agree has the
wrong reading. In fact the whole block can be taken between
two indices bracketing the change on the original path.
At least three color changes occur on the reverse path.
The names witnessing the consecutive errors are allowed to vary.

This conclusion applies simultaneously to all one-change paths
with the given endpoints. In particular, no one-change path with
these endpoints can use any of the forbidden vertices, even in
a different order. At a first failure of the
[one-change question](Cut-Paths.md#relation-to-instability-in-consensus)
such paths of length $p$ exist with **any** $R$ and any one
prescribed point of $B$, by
[the tight-path reduction](Two-Spare-Paths.md#necessary-configurations-at-a-first-failure).
This includes any saving at $n=14$ by [the theorem at thirteen](Thirteen-Signs.md).

## Two constant sets of names

Write $C$ for the names present at both $X_0,X_p$, and $D_0$
for those absent at both. Call a $p$-set $U\subset M$ admissible
when
$$
         C\subseteq P(R\cup U),\qquad D_0\cap P(R\cup U)=\varnothing .
$$
By [tightness at three changes](Three-Spare-Paths.md#paths-with-three-changes)
and [the two-point calculation](Two-Spare-Paths.md#repeated-names-at-both-ends),
$$
   |C|=|D_0|=2s+1,\qquad P(X_t)=C\sqcup A_t ,
$$
where $A_t$ uses only the names on which the two endpoints
differ. Every $U_t$ is admissible. Indeed either two-exchange
completion gives a geodesic to the complement with three
changes. Every name changes exactly once on that geodesic.
The offsets along the original path are one and then zero.
In particular, if $a<b$ bracket the change, then
$$
                      |A_a\triangle A_b|=2s(b-a)+1.            \tag{1}
$$

## Four simultaneous comparisons

Call an index $t$ good when $\bar U_t$ is also admissible.
In particular $0,p$ are good. At a good index the vertex
$Z_t=B\cup U_t$ complements $R\cup\bar U_t$. It differs from
$X_t$ on every name in $C\cup D_0$. These $4s+2$ differences
already fill both exchanges. Hence
$$
                          P(Z_t)=D_0\sqcup A_t .
$$
For each $i\in R,j\in B$ put $Y_t^{ij}=X_t-i+j$.
Both steps through this vertex are full, and no name can
change twice. Using the
[loss and gain capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
we have
$$
 P(Y_t^{ij})=A_t\sqcup(C\setminus L_i^t)\sqcup H_j^t,\qquad
 |L_i^t|=s+z(X_t),\qquad |H_j^t|=s+1-z(X_t),
$$
where $L_i^t\subseteq C$ and $H_j^t\subseteq D_0$. The
dependence is on the indicated point alone at each $t$.

If $a,b$ are good and bracket the change, the sets $L_i$
lose one unit in size and the sets $H_j$ gain one. Thus
for **all four** choices of $i,j$ we obtain from (1)
$$
 \begin{aligned}
 E(Y_a^{ij},Y_b^{ij})
    &=1+|L_i^a\triangle L_i^b|+|H_j^a\triangle H_j^b|\\
    &=3+2|L_i^b\setminus L_i^a|+2|H_j^a\setminus H_j^b| .
 \end{aligned}                                                  \tag{2}
$$
Consequently $b-a\ge r$. When $b-a<q$ both set differences
in the last line must vanish, so every loss list shrinks by
inclusion and every gain list grows by inclusion.

Take the last good index before the change and the first good
one after it. All $b-a-1\ge r-1$ intervening indices fail the
test. This proves the consecutive assertion. The reverse order
has opposite endpoint colors, and any single change would have
made all its vertices admissible, proving the remaining claim.

## Locating the change

Let $c$ be the first low index, and take $a<c\le b$.
Even **one** good index among $a,b$ implies $b-a+2\ge r$.
Indeed if $a$ is good then
$$
     D(P(Z_a),P(X_b))=4s+2+2s(b-a)+1,\qquad E(Z_a,X_b)=3 .
$$
If $b$ is good use $X_a,Z_b$. In particular
$$
                        r-2\le c\le p-r+3
$$
by using the two ends separately. Every index from
$c+3-r$ through $c+r-4$ is bad, by comparison with $c$ on
the left and $c-1$ on the right. The block obtained above
therefore has length at least $\max(r-1,2r-6)$.

## A version using signs alone

For any antipodal coloring with no one-change geodesic to
a complement, fix the ordered exchanges of $U_0$ to $U_p$.
Of the **six choices** of a pair of the remaining four
points to carry along, at most one can give a one-change
path. Indeed if $R$ works then the four choices intersecting
it in one point fail by [the two-point argument](Two-Spare-Paths.md#necessary-configurations-at-a-first-failure).
The last choice gives $Z$. Its initial and final colors agree
with those of $X$, by making both spare exchanges at either
end. If $Z$ also has a single change, it changes at the same
step as $X$. Otherwise follow the still-high path up to a
disagreement, make both spare exchanges and follow the now-low
path to the end. This reaches the complement with one change.

Consequently, if both paths work, at every index all four
intermediate vertices $Y_t^{ij}$ must be of the color opposite
to $X_t,Z_t$. Otherwise make both spare exchanges there through
a vertex of the same color, again reaching the complement with
one change. But then the four intermediate paths themselves
have a single change, a contradiction.
