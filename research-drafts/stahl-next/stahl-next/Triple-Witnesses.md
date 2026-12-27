# Exchange arrays with three partners

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## When two points repeat the same color

Keep six-set coverage and the two
[active hypotheses](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Suppose each inactive miss has at most three inactive partners.
Use [aligned edges and good points](Twin-Witnesses.md#witnesses-at-one-edge).

Suppose for an aligned pair $C,D$ there are only three good
points $X\subset C$. Then we can write
$$
  U=X\sqcup D\sqcup K\sqcup\{j\},\qquad |X|=|K|=3 ,
$$
so that the three partners of $D$ are
$$
                     C_a=X\cup(K-a),\qquad a\in K .
$$
Each $C_a,D$ is aligned with tips $j,a$ of colors $2,3$.
In each such pair the good points in $C_a$ are exactly $X$.

**If $D$ has all five points good in each of these pairs, there
are at least 91 misses.** We also give a bound when the same
structure occurs on the other side with a different repeated
color.

To verify the description, each bad point $r$ of $C$ needs
an additional inactive partner at $D$, by
[witness propagation](Witness-Propagation.md#a-missing-witness-forces-another-distinguished-edge).
The two bad points $r,s$ exhaust the additional partners.
If they repeat different colors then $D+r,D+s$ show these
different colors, 2 and 3, and $D+x$ shows 1 for $x\in X$.
The pairs $rx,sx$ are labeled, since $x$ has two incident
labels and neither pair has an inactive opposite.
Thus $rs$ must be blank to avoid a rainbow. Its incident
label sets cannot be equal singletons, since $rx,sx$ have
distinct labels. This would require a fourth inactive partner.
So both repeat the same color, say 3. Taking $K$ to consist
of these two points and the original tip of color 3 gives
the assertions. Indeed the new partners are aligned by the
same propagation proof, and at each one the other two force
two bad points, leaving all of $X$ good.

## One side has five good points

Write $Y=D$ and suppose all $Y$ are good in all three pairs.
Use the [exchange cells](Twin-Witnesses.md#one-and-two-exchanges)
on $X\times Y$. Selection agrees on the three pairs.
At an unselected cell there are four misses, all inactive.
The three partners of $Y-y+x$ have all the points in
$X-x+y$ good. Indeed the two points from $K$ in each partner
are already bad and [at most two are bad](Witness-Propagation.md#the-two-sets-of-good-witnesses).
At a selected cell the witnesses persist on both sides.

Let $u$ count unselected cells. The four base misses and these
cells give at least $25+3u$ misses. Each cell gives at least
one and an unselected cell three more. In each row some
$Y-y+x$ is colored by coverage of $Y+x$, giving three
opposite misses instead of one. In particular $u\le12$.

For $x\in X$, a pair $p=\{y,w\}\subset Y$, and
$b\in K\cup\{j\}$ put
$$
                       W(x,p,b)=(Y\setminus p)+x+b .
$$
Count a triple $(x,p,a)$ for $a\in K$ as bad if $W(x,p,j)$
and $W(x,p,a)$ do not have colors 2 and 3 respectively.
This needs unselected cells at both $(x,y)$ and $(x,w)$.
Further, $w$ must be a bad point of $Y-y+x$ in the exchanged
pair indexed by $a$ at $(x,y)$, and conversely $y$ at $(x,w)$.
Thus for fixed $x,a$ the bad pairs form a graph of degree at
most two on the unselected columns of row $x$. Their total
number $b_0$ over $x,a$ satisfies
$$
                              b_0\le3u .
$$
Each bad triple requires at least one $W$ missed, since when
both are colored they give a good point with the specified
colors. Each missed $W$ is used at most three times, so there
are at least $b_0/3$ further misses.

### Two layers matched across the three points

For each $x,p,a$ as above consider two sites
$$
 \begin{aligned}
              L(x,p,a)&=(X-x)\cup p\cup\{a\},\\
              R(x,p,a)&=\{x\}\cup p\cup(K-a).
 \end{aligned}
$$
Each layer has 90 sites. They are disjoint from the previous
lists of sites, as seen from the counts in $X,Y,K$ and
the presence of $j$.

All but at most $b_0$ sites $L$ are restricted to color 1.
Indeed choose $z\in X-x$ and $t\in Y\setminus p$. From cell
$(z,t)$ in the pair for $a$ we have
$\{x,t\}\cup(K-a)\cup\{j\}$ of color 2, by the good points
on the side from $C_a$ or persistence. It is disjoint from
$L(x,p,a)$. For a fixed cyclic permutation $\sigma$ of $K$
of order three, $W(x,p,\sigma(a))$ is also disjoint and has
color 3 unless $(x,p,\sigma(a))$ is bad.

All but at most $b_0$ sites $R$ are also restricted to 1.
Either row $z\in X-x$ with $(z,p,a)$ good supplies the
two witnesses $W(z,p,j)$ and $W(z,p,a)$, both
disjoint from $R(x,p,a)$. If $d$ rows are bad for $p,a$,
there are only $\binom d2\le d$ exceptions since $d\le3$.

Match $L$ to $R$ keeping $x,a$ and using disjoint pairs in
$Y$. Such a matching exists by regularity of the bipartite
graph of disjoint pairs. The matched sites are disjoint.
Hence there are at least $90-2b_0$ more misses. In total
we obtain
$$
     25+3u+\frac{b_0}3+90-2b_0\ \ge\ 115-2u\ \ge\ 91 .
$$

## Both sides repeat twice in different colors

Suppose $C,D$ each have just three good points and their two
repetitions are in different colors. Then there are **at least
114 misses**.

Write $X,Y$ for the three good points on the two sides. The
remaining ground has triples $K,J$ repeating colors 3 and 2
respectively, including the two original tips. The six bases
$$
                 C_a=X\cup(K-a),\qquad D_b=Y\cup(J-b)
                 \quad (a\in K,\ b\in J)
$$
are inactive and every cross pair is aligned with tips $b,a$.
Indeed first keep $D$ fixed and use the three aligned pairs
with $C_a$. In each pair both points of $J$ in $D$ are bad,
since their exchanges with the tip in $J$ give the other two
inactive partners of $C_a$. Applying the three-partner
description again gives the assertion.

The nine exchange cells on $X\times Y$ each give at least
three misses by pairing the two triples of sites. Moreover
at each cell the ordinary points in the exchanged sets are
good throughout. At a selected cell this is persistence. At
an unselected cell the complete bipartite graph of inactive
partners persists, again using both bad positions on the
two points of the corresponding triple.

Now take a triple $S$ meeting both $X,Y$ in their union
and any $a\in K,b\in J$. The site $S+a+b$ can use only
color 1. Indeed choose $x\in X\setminus S$, $y\in Y\setminus S$
and $a'\ne a$, $b'\ne b$ in their respective triples.
The opposite witnesses
$$
          \{x,y\}\cup(K-a)+b',\qquad
          \{x,y\}\cup(J-b)+a'
$$
have colors 2 and 3 respectively. The first comes from
$C_a$ by exchanging one of $X-x$ for $y$ and replacing the
other by $b'$, and the second symmetrically from $D_b$.

Pair the 18 such triples $S$ by complementation in $X\cup Y$.
Between the two sides of each pair use cyclic permutations
of $K,J$ to match their nine sites into disjoint pairs.
This gives $9\cdot9=81$ more misses, separate from the
earlier sites since each meets both $K,J$. The total is
at least $6+27+81=114$.

## A complete group of three by two

Here is a companion result with one fewer repeated point. Take
disjoint $X,Y,K,J$ of sizes $3,4,3,2$ covering the ground.
Assume each
$$
                 C_a=X\cup(K-a),\qquad D_b=Y\cup(J-b)
                 \quad(a\in K,\ b\in J)
$$
is inactive, all six cross pairs are aligned with tips $b,a$
in color order $2,3$, and $X,Y$ are good points in these pairs.
Then there are at least **119 misses**.

All six pairs agree on selection at each of the twelve cells.
Write $u$ for the number of unselected cells. These cells and
the bases give at least $5+24+3u$ misses, since there are two
disjoint pairs per cell and all five sites are missed at each
unselected cell. At such a cell the good points on the side
from $C_a$ include all three ordinary points as before. On
the side from $D_b$ the one point of $J-b$ is already bad,
since replacing it by $b$ gives the other exchanged partner.
Thus at most one ordinary point there can be bad.

Take all sites $S+a+b$ with $S$ a mixed triple on $X,Y$,
$a\in K,b\in J$. None can use color 2. Choose
$x\in X\setminus S$, $y\in Y\setminus S$, $b'\in J-b$.
Then $\{x,y\}\cup(K-a)+b'$ is colored 2 by the same
exchange argument as in the preceding section. Also if
$S$ meets $Y$ in just $y$, the site $D_b-y+a'$ for any
$a'\in K-a$ gives a disjoint witness of color 3.

For $S$ of the form $\{x,y,w\}$ with $x\in X$, $y,w\in Y$,
let $x',a'$ be the successors of $x,a$ in fixed cycles of
$X,K$. The disjoint site
$$
                         D_b-y-w+x'+a'
$$
has color 3 unless $(x',y),(x',w)$ are both unselected,
with $w$ bad in the exchanged set from $D_b$ in the pair
for $a',b$ at $(x',y)$, and conversely $y$ bad at $(x',w)$.
For fixed $a',b,x'$ the exceptional pairs of columns are
disjoint by the one remaining bad position. Summing over
$x'$ gives at most $u/2$ pairs for each $a',b$. The cyclic
choices are bijections, so the total number of exceptional
sites $S+a+b$ is at most $3u$.

Match the thirty mixed triples into disjoint pairs. Number $Y$
from 0 to 3. For each $x\in X$ match the four triples
$(X-x)+y$ in order of $y$ to $x$ with the pairs
$12,03,13,02$ respectively. This leaves $x$ with $01$ and
with $23$ for each $x$, which match across the two pairs by
a cycle on $X$. At the same time change both $a,b$ by
fixed cyclic permutations. This gives 90 disjoint pairs,
so at least $90-3u$ further misses. All these sites use both
$J,K$, giving the asserted total.

## When the second side has a different repetition

Consequently if one side of an aligned edge has only three
good points and the other has a bad point repeating the other
color, there are **at least 114 misses**.

Indeed use the first description with $D$ and the three
partners $C_a$, taking color 3 for their repeated color. Say
$t\in D$ repeats color 2 at $C_{a_0},D$. Put $Y=D-t$ and
$J=\{j,t\}$, so $D=D_j$. Its exchange $D_t=Y+j$ is an
inactive partner of $C_{a_0}$ and aligned with it. Since
$D_t$ is disjoint from every $C_a$, it also has three partners.
In its pair with $C_{a_0}$ the two points from $K$ in
$C_{a_0}$ are already bad. Applying the three-partner
description again gives all three aligned pairs at $D_t$,
with the same ordinary set $X$ and tips $t,a$ in color order.

If some $y\in Y$ is bad on the side $D_b$ in any of the
six pairs with $b\in J$, it is a second bad point there,
besides the other member of $J$. The two repeat color 2
since replacing that other member by $b$ gives the other
known inactive partner. Thus this pair has two repetitions
on both sides in different colors, giving 114. Otherwise
we have the three by two case, giving 119.
