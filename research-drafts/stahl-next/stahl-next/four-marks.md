# Four weighted points at every order

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On five-subsets of $n\ge10$ points with nonnegative integer
weights supported on at most four points, the price of
$1+e(S)$ is **$n-8+W$**, where $W$ is the sum of the weights
and $e(S)$ their sum on $S$.

The upper bound uses an ordinary Kneser coloring and extra
stars. Through thirteen points use complementary pairs,
Erdős–Ko–Rado and the theorems at
[twelve](twelve.md#theorem) and [thirteen](thirteen.md#theorem).
Here is a proof for all larger orders. Two operations will let
us use the same signs across all the large ordinary palettes.
One replaces a symbol at two triples by an ordinary name.
The other uses a short path in a Schrijver cycle to force the
outcome of a comparison at a triple and a pair.

## What remains to fill

Write $n=m+4$, $p=m-8\ge2$. Suppose $p+3+W$ names suffice.
Keep exactly the demand, with one name chosen at each ordinary
site. Write $U$ for the ordinary points and $O$ for the chosen
ordinary names. We use the following [notation and palette
rules](four-signs.md#palettes).

* $P(A)$ consists of the ordinary names used inside $U\setminus A$.
  It has size at most $p+2$ for $A$ nonempty.
* $V_i(X)$ is the palette at a four-set $X$ with mark $i$.
  $M_{ij}(A)$ is the palette at a triple $A$ with marks $i,j$.
  Write $H(A)=\bigcap_{j\ne1} M_{1j}(A)$.
* $K_i(E)$ is the complement of the palette at a pair $E$ with
  the three marks other than $i$. It has size $p+2+w_i$ and
  contains $P(E)$. It contains $V_i(X)$ whenever $X$ avoids $E$.
  Thus if $K_i(E)$ contains a list $D$ of size $p+2$, each
  such $V_i(X)$ meets $D$.

By [the ordinary bound](four-cores.md#theorem), $|O|=p+3$ or
$p+4$, with the second case possible only at $m=10,11$.

We use the [four sign rules](four-signs.md#a-sign-at-two-four-sets)
and [local replacement at two pairs](four-palettes.md#local-replacement-at-two-pairs).
We are free to order the names in the first column for $\alpha$,
to order the lists $K_1$ for $\gamma$ and to order the tuples
$M$ for $\beta$ at two triples with a common ordinary list $D'$
of size $p+1$. For this last order we can make a separate choice
for each $D'$. Indeed all uses of constancy keep one triple fixed,
and hence keep $D'$ fixed. There is no distinguished list here.

By the [boundary and parity calculation](four-cores.md#two-kinds-of-boundary-at-size-two)
it suffices to fill the remaining cells $(E,\{b\})$ satisfying
$$
   |E|=2,\quad P(E)=P(\{b\})=D,\quad |D|=p+2,\quad
   P(J)=D\text{ for some pair }J\text{ containing }b.       \tag{1}
$$
Indeed the other size-three obstructions, even if present, have
zero aggregate contribution. An odd count would require some
$t_{ib}=t_{bi}=1$, hence a pair $E$ containing $i$ with
$x(E,b)=1$ and a pair $J$ containing $b$ with $P(J)=D$.
This use of parity works for arbitrary comparison orders above.
The distinguished list in the earlier argument was used only
to remove some of the size-three obstructions in advance.

## A triangle and a further pair

Fix (1). **There is no triple $A$ containing $E$ and avoiding
$b$ such that all $K_i(I)$ with $I$ a pair of $A$ contain $D$.**

Suppose there is such a triple. An ordinary four-set $X$ with
$V_i(X)$ missing $D$ entirely has to meet each pair in $A$ and
also $J$. We prescribe a path on ordinary points on which no
stable set can do this.

If $J=\{b,t\}$ with $t\in A$, write $A=\{u,t,v\}$ with
$u\in E$. Prescribe the path $b,u,t,v$. Hitting all pairs
requires both $u,v$, excluding both $b,t$. If $J$ misses $A$,
write $A=\{u,v,x\}$ with $u\in E$ and use $b,u,v,x,t$.
The forced $u,x$ again exclude $b,t$.

Complete this path to a cyclic order of all $n$ points. Every
ordinary site whose chosen name lies outside $D$ contains
$b,u$, since deleting either leaves exactly $D$. So every
stable site with at most one mark has a name in $D$. Two
disjoint stable sites without one would have to use two marks
each and exhaust the four marks. They require $W+2$ names
where only $W+1$ remain. Thus the stable sites without a name
of $D$ are intersecting. One extra name colors them all,
giving $p+3$ names where Schrijver requires $p+4$.

## Comparison orders

For $\alpha$ in the first column and for $\gamma$ on $K_1$
compare characteristic vectors in the **same order**, preferring
a one. Put all names outside $O$ first, in any order, then the
ordinary names. Call earlier names higher.

If $|O|=p+4$, consider all lists $D$ of size $p+2$ left by at
least three separate singleton deletions. The pairs $O\setminus D$
are disjoint for different lists, since a name lost by six points
would have a core of size six. There are at most two such pairs.
Indeed six colors with cores of size at least three cover at most
$6\binom{m-3}2$ ordinary sites. At ten points this is less than
$\binom{10}5$ and at eleven even a seventh color contributes at
most $\binom{10}4$ more, still too few. Choose the order within
$O$ so each of the pairs contains the highest or the lowest
ordinary name. If $|O|=p+3$, any order works.

Here is the order for $\beta$ at two triples with common list
$D'$ of size $p+1$. We give priority to **absence** of a
specified name from $H$, then in one case absence of a second
name, breaking remaining ties by any total order of the tuples.
The sign points toward the preferred tuple.

* If $|O|=p+3$, test the lower of the two names of $O\setminus D'$.
* If $|O|=p+4$, there is at most one pair $G=O\setminus D$ as
  above inside the three names of $O\setminus D'$. If present,
  test first the unique name outside $G$ in these three. If
  exactly one member of $G$ is an extreme of $O$, test that
  extreme second. Without such a pair use any total order.

## A triple opposite a pair

We claim that **every $\gamma$ introduced at a triple and a
pair extending (1) points toward $E$**.

The triple $A$ must contain $E$, since the pair $F$ has list of
size $p+1$. Thus $b\in F$ and
$$
             P(A)=P(F)=D'=D-\{a\}.
$$
The [rule](four-signs.md#a-triple-and-a-pair) needs two opposite
$\beta$ signs. One comes from a fixed four-set $X\supset A$
with opposite variation on four-sets $Y,Y'\supset F$.
Write $C=D'-\{c\}$ for the common ordinary list at these
four-sets. The other comes from triples $A,B$, $B\supset F$,
with $P(B)=D'$ and both $\alpha$ signs. It must point **away**
from $A$.

Write
$$
 R_i=K_i(E)\setminus D',\qquad L_i=K_i(F)\setminus D',
 \qquad R=R_1,\quad L=L_1.
$$
Each list in column $i$ has size $w_i+1$, and each $R_i$ contains
$a$. From [the variation identities](four-signs.md#detecting-a-change),
$$
 V_1(Y)\cup V_1(Y')=R\cup\{c\},\qquad
 V_j(X)=L_j,\qquad L_j\cap R=\varnothing\quad(j\ne1).       \tag{2}
$$
Indeed $V_j(X)$ lies in $L_j\cup\{c\}$ and avoids
$R\cup\{c\}$. Also $R\subseteq H(B)$ by
[the complementary pair palettes](four-signs.md#palettes),
since $Y,Y'$ avoid $A$.

We have $V_1(X)\subseteq L\cup\{c\}$. If it contains $c$,
then for each $j\ne1$ the column $V_j(Y)$ avoids $c$ and
meets $D$, so contains $a$. Every pair of $A$ is disjoint from
$Y$, so all three lists $K_j$ for that pair contain $D'\cup\{a\}$.
In column one all its pairs have the same $K_1$ as $E$ by the
variation. This contradicts [the triangle and further pair](#a-triangle-and-a-further-pair).
Consequently
$$
                             V_1(X)=L.                         \tag{3}
$$

Suppose $\gamma$ points away from $E$, so $L>R$.
Then $L,R$ agree outside $O$. Otherwise the larger outside part
of $L$ would beat both varying first columns in (2), contrary
to the change of $\alpha$. For the same reason the highest
ordinary name cannot belong to $L\setminus R$ since any such
name differs from $c\in D'$. The two lists differ by exchanging
one ordinary name, as there are at most three outside $D'$ in
$O$. Write $L\setminus R=\{z\}$. It is higher than the displaced
name, so it is not the lowest ordinary name either. Since $a\in R$,
$$
                  z\in O\setminus D,\qquad
                  z\text{ is neither extreme of }O.            \tag{4}
$$

We verify that the chosen $\beta$ order favors $A$ over $B$,
a contradiction. If $a\notin H(A)$ the first test already gives
this conclusion. Indeed $a\in H(B)$, and in the case $|O|=p+3$
it is the lower of $a,z$.

Suppose then $a\in H(A)$. We show that
$$
            L\subseteq H(A),\qquad R\not\subseteq H(A).       \tag{5}
$$
Take an $\alpha$ pointing toward $A$ at the two triples $A,B$.
If it comes from a four-set $X_0\supset A$ opposite $B$ with
$P(X_0)=D'$, all columns of $X_0$ equal the $L_i$.
The other possible source is two four-sets $X_0,Y_0$ extending
$A,B$ with common ordinary list $D'-\{d\}$. For $j\ne1$,
$V_j(Y_0)$ avoids $a$, by comparison with $M_{1k}(A)$ for
$k$ different from $1,j$. As it lies in $R_j\cup\{d\}$, it
must contain $d$. Hence $X_0$ avoids $d$ in every column and
again all its columns equal the $L_i$. The complementary pair
rule now puts $L\cup L_j$ inside $M_{1j}(A)$ for every $j\ne1$.
This proves (5), since $R$ and $L_j$ are disjoint by (2)
and have combined size $w_1+w_j+2$.

By (5) and $a\in H(A)$, $R$ has another ordinary name besides
$a$ that is missing from $H(A)$. Thus $|O|=p+4$, and this
name is the member of $G=O\setminus D$ other than $z$.
By (4) it is the extreme in $G$. It belongs to $H(B)$, so the
second test favors $A$. This proves the claim.

## Removing the signs from two triples

For the calculation of the boundary at (1) we can now dispense
with every $\gamma$ introduced at two triples. We give the
chain comparison explicitly because the original choices on
other cells must be left intact.

On the proper extensions of $(E,\{b\})$, consider such an
introduction at $(A,B)$ with $P(A)=P(B)=C$ of size $p$.
All pairs $F$ of $B$ have the same $K_1(F)=K$. This list
misses part of $D$. Indeed a fixed four-set $Y\supset B$ with
opposite variation has $V_j(Y)$ avoiding $K\setminus C$ for
$j\ne1$. These columns avoid $C$ as well and meet $D$ by the
pair $E$. Choose $d(K)\in D\setminus K$ once per list $K$.
It is one of the two names in $D\setminus C$.

In a second system of chains replace this introduction by the
**positive** sign of the other name in $D\setminus C$, passed
to all smaller faces down to our fixed cell as usual. Keep all
other rules and signs as originally computed, in particular
the $\gamma$ signs from a triple and a pair.

At every proper extension affected by a replacement the enlarged
ordinary lists are unequal. This holds even when we allow all
the old symbols as well.

* With $A$ fixed, the negative ordinary list is $C$ and the
  positive addition lies outside it.
* At a proper extension $(E,B_0)$ choose a pair $F\subseteq B_0$
  once. This is possible since $b\in B_0$ and $|B_0|\ge2$.
  Every introduction reaching this face has $B\supseteq B_0$,
  hence $F\subset B$. Constancy on the three pairs of each
  such $B$ forces $K=K_1(F)$ for all these introductions.
  Even if their lists $C$ differ, none adds $d(K_1(F))$.
  Before additions the positive ordinary list is
  $P(B_0)\subseteq P(F)\subseteq K_1(F)$, so it still misses
  this name afterwards. The negative list $D$ contains it.

Hence these complexes are cones. Take the original chains
$F_\sigma$ unchanged wherever no replacement reaches the face.
On affected proper extensions both the alternative chains
$G_\sigma$ and the comparison chains $H_\sigma$ exist by
coning in order of increasing dual dimension, with
$$
 \partial H_\sigma=F_\sigma+G_\sigma+
                           \sum_{\rho\gtrdot\sigma}H_\rho .
$$
Use zero comparison chains on unchanged faces. The cycle
calculation and cancellation are as in
[the comparison at two pairs](four-palettes.md#comparing-the-boundaries).

At $(E,\{b\})$ all additions already belong to $D$, and no
$\delta$ is available. In the alternative system the only
remaining $\gamma$ signs point toward $E$. Its boundary sum
therefore bounds by coning, or is zero by dimension if no
$\gamma$ remains. Summing the comparison formula over
immediate enlargements shows that the original boundary also
bounds in the original complex. This fills (1) and proves
the theorem.
