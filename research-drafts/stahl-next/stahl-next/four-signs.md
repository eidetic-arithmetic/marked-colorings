# Four marks and the first varying column

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $m+4$ points, $m\ge10$, give four designated points
nonnegative integer weights $w_i$ of total $W$. Let $U$ be the
other $m$ points, and put $p=m-8$. Suppose $p+3+W$ names supply
$1+e(S)$ on five-sets, disjoint sets using disjoint palettes.
Choose a single name per ordinary site, and keep exactly the
demand at each marked site.

Then **some $m-2$ ordinary points see $p+2$ chosen names**.
This is the maximum even on $m-1$ ordinary points by the
demand on the opposite five-set. Thus the same names suffice
on adding either of the two omitted points separately.

We prove this by assigning signs to small disjoint sets, as in
[the three-mark proof](three-marks.md#one-extra-symbol). A new
feature is that the first marked column detects a change of sign
even when several columns can vary.

## Palettes

Let $P(A)$ consist of the ordinary names seen inside $U\setminus A$.
Suppose
$$
               |P(A)|\le p+1\qquad (|A|\ge2).
$$
At a four-set $X$ in $U$ write $V_i(X)$ for the palette on $X+i$.
At a triple $A$ write $M_{ij}(A)$ for the palette on $A+i+j$.
At a pair $E$ write $K_i(E)$ for the **complement** of the palette
on $E$ with all marks other than $i$. Thus
$$
 |V_i(X)|=w_i+1,\qquad |M_{ij}(A)|=w_i+w_j+1,\qquad
 |K_i(E)|=p+2+w_i .
$$
Each actual palette at a trace avoids $P$ of that trace, so in
particular $K_i(E)$ contains $P(E)$. When $X$ avoids $E$ we have
$V_i(X)\subset K_i(E)$.

Here are two rules for any triple $A$.
For $\{i,j,k,l\}$ the four marks, all $V_i(X),V_j(X)$ over
four-sets $X$ avoiding $A$ avoid $M_{kl}(A)$. Consequently
their union outside any $C\subseteq P(A)$ of size $p$ has size
at most $w_i+w_j+2$.

For disjoint triples $A,B$ with $P(A)=P(B)=D$ of size $p+1$,
$M_{ij}(A)$ and $M_{kl}(B)$ partition all names outside $D$.
Thus for every $X$ avoiding $B$,
$$
                    V_i(X)\setminus D\subseteq M_{ij}(A).
                    \tag{1}
$$
In particular either tuple of six pair palettes determines the other.

## A sign at two four-sets

Work with ordered disjoint pairs of traces. An extension enlarges
each trace on its own side, possibly leaving it fixed. Any sign
introduced at a pair is available also at every smaller pair it
extends. Reversal of the sides reverses signs. Use four auxiliary
symbols $\alpha,\beta,\gamma,\delta$, each with two possible
signs. Saying that a sign points to one side means positive for
the first side and negative for the second.

At $(X,Y)$ of sizes $(4,4)$ with $P(X)=P(Y)=C$ of size $p$,
give $\alpha$ the sign pointing to the lexicographically greater
of the two vectors $V(X),V(Y)$. Use the four columns in order
and characteristic vectors in a fixed order of names within each
column. The vectors differ. If they agreed the four columns would
be pairwise disjoint by comparing opposite sides at different marks.
They need $W+4$ names and only $W+3$ are outside $C$.

At sizes four and three with equal palettes of size $p+1$, give
$\alpha$ the sign toward the four-set. At these sizes with equal
palettes of size $p$, introduce $\beta$ toward the four-set
**only if both signs of $\alpha$ are available**.

## Detecting a change

Suppose this last rule introduces $\beta$ at $(A,Y)$, $A$ a triple,
$Y$ a four-set, $P(A)=P(Y)=C$. Two extensions $X,X'$ of $A$ give
opposite signs when paired with $Y$.

**The first columns $V_1(X),V_1(X')$ differ.** Indeed if equal,
they must both equal $V_1(Y)$ for the comparisons to differ. But
then for every $j\ne1$, $V_j(X),V_j(X')$ avoid this first column.
All three sets of names lie outside $C$. Using any triple of $Y$
in the first union bound above leaves room for at most $w_j+1$
names in $V_j(X)\cup V_j(X')$, forcing equality in every column.

It follows for **every** pair $F\subset Y$ that
$$
           K_1(F)=C\cup V_1(X)\cup V_1(X').                \tag{2}
$$
The inclusion into the left side and its size force this identity.
Write $H=K_1(F)\setminus C$, of size $w_1+2$. For $j\ne1$,
$$
       V_j(Y)\cap H=\varnothing,\qquad V_j(X)\cap H\ne\varnothing.
                                                               \tag{3}
$$
The first assertion uses disjointness from both extensions, and
the second uses the same two-column union bound at a triple of $Y$.

## Signs at two triples

Let $A,B$ be disjoint triples with equal palettes.

* If the common palette $D$ has size $p+1$ and both $\alpha$
  signs occur, give $\beta$ the sign comparing the two tuples
  $M(A),M(B)$ by any fixed total order.
* If the common palette $C$ has size $p$ and both $\beta$ signs
  occur, give $\gamma$ the sign comparing $K_1(E),K_1(F)$ for
  any pairs $E\subset A,F\subset B$. Use a fixed total order
  throughout, pointing to the greater entry.

For the first rule the tuples must differ. If equal, write
$H_i=\bigcap_{j\ne i}M_{ij}(A)$. These four sets are pairwise
disjoint, since opposite pairs of entries are complementary outside
$D$. As $H_i\cup H_j\subseteq M_{ij}(A)$, at most one index has
$|H_i|\ge w_i+1$. A four-set $X$ extending $A$ and avoiding $B$
has $V_i(X)\setminus D\subseteq H_i$ by (1), and likewise in
reverse. So no such four-set can have palette $P(X)=D$. In any
extension $(X,Y)$ giving $\alpha$ with common $p$-set $C\subset D$,
at least three columns on each side would need the same single
name of $D\setminus C$, impossible. This rules out all sources
of $\alpha$ under the equality assumption.

For the second rule the two $\beta$ signs come from opposite
choices of the fixed four-set in (2). Hence each side gives a
constant $K_1$ on its three pairs. The two constants differ.
Indeed if they agreed, take $Y$ fixed as in (2), extending $B$.
Then $V_j(Y)$ avoids $H$ for $j\ne1$. The opposite variation
provides two first columns with union $H$ on four-sets extending
$B$ and avoiding $A$. Together with $V_j(Y)$ these violate the
two-column union bound at $A$.

## A triple and a pair

At $(A,F)$ of sizes three and two with $P(A)=P(F)=D$ of size $p+1$,
introduce $\gamma$ only when both $\beta$ signs occur.
Compare $K_1(E)$ and $K_1(F)$ for any pair $E\subset A$ as above,
pointing toward the triple in a tie.

Indeed all $\beta$ signs from two triples point the same way, as
$M(A)$ determines the opposite tuple. A $\beta$ from sizes four
and three must point toward the side of $A$, since $A$ itself
sees $p+1$ on its complement. Thus both kinds occur. For the
second kind there is a fixed four-set $X\supset A$ and a varying
opposite four-set. By (2) all pairs of $A$ have the same $K_1$.

The following consistency at two pairs is crucial.
**If $P(E)=P(F)=D$ has size $p+1$, at most one sign of
$\gamma$ is available at $(E,F)$.** This follows from the
comparison rule if $K_1(E)\ne K_1(F)$. Suppose they agree.
The two-triple rule for $\gamma$ cannot contribute. To have
both signs, there must be extensions of the triple-and-pair kind
in both directions. Put
$$
             L_i=K_i(F)\setminus D,\quad R_i=K_i(E)\setminus D,
             \qquad S=L_1=R_1 .
$$
These lists have size $w_i+1$ in column $i$.

Take the fixed $X\supset E$ with opposite variation from one
triple-and-pair rule. Write $C=D-\{c\}$ for the $p$ names of
this variation. By (2) and (3), $V_j(X)$ for $j\ne1$ avoids
$S\cup\{c\}$ and lies in $L_j\cup\{c\}$. Thus it equals $L_j$.
The opposite variation gives the other half of
$$
              L_j\cap S=R_j\cap S=\varnothing\quad(j\ne1).
                                                              \tag{4}
$$

Now consider **any** two triples $A\supset E,B\supset F$ with
$P(A)=P(B)=D$ that could have supplied $\beta$ for the rule.
An $\alpha$ extension to a four-set $X$ opposite $B$ with
$P(X)=D$ is impossible. Its columns would be the $L_i$, and
(1) would put the disjoint $S,L_j$ in $M_{1j}(A)$, one too many.
The reverse case is identical.

The only remaining $\alpha$ extensions are pairs $(X,Y)$ with
$P(X)=P(Y)=D-\{c\}$ for some $c$. The lists at $X$ lie in
$L_i\cup\{c\}$, those at $Y$ in $R_i\cup\{c\}$. On each side
either the first column contains $c$ or all three other columns
contain $c$, by (1) and (4). Disjointness between sides forces
$c$ in the first column alone on both sides. Thus all columns
$j\ne1$ are fixed at $L_j,R_j$ respectively. Moreover
$$
          V_1(X)\setminus\{c\}=M_{1j}(A)\setminus L_j
                    \qquad(j\ne1)
$$
by (1), (4) and the sizes. The analogous formula holds on the
opposite side. Therefore the comparison of the two vectors is
fixed, since adding the same $c$ to both first columns does not
change it. There cannot be two $\alpha$ signs here, contradicting
the necessary source of $\beta$. This proves consistency.

## Filling the signed faces

At sizes three and one with equal palettes of size $p+1$ and
both signs of $\gamma$ available, introduce $\delta$ pointing
toward the triple. This is the last rule.

Use the [dual cells](three-marks.md#one-extra-symbol), with
positive ordinary names from $P(B)$, negative from $P(A)$, and
the signed symbols available at $(A,B)$ by all the rules above.
These complexes shrink under enlargement. Fill the nonsmall
cells by subdivision as before. On a small face of total size $s$
we need to fill a cycle of dimension $m-s-1$. If the signed lists
differ we can cone. If equal, with common size $h$, the complex
is a sphere of dimension $h-1$, so only $h=m-s$ can obstruct
filling. All cells here have $m-s\ge2$. Choose fillings in
opposite pairs.

Here is the full check for equal ordinary palettes, writing $q$
for their size. A symbol available in only one sign gives a cone.

* At $s=8$ the only possible obstruction is $q=p$, handled by
  $\alpha$. At $s=7$ use $\alpha$ for $q=p+1$ and $\beta$ for
  $q=p$ if both signs of $\alpha$ occur.
* At $s=6$ with two triples use their two rules for $q=p+1,p$.
  In the first case no $\beta$ comes from a larger face since
  one triple would stay fixed. In the second case we need both
  $\alpha$ and $\beta$ in both signs to reach $p+2$. With a
  four-set fixed, at $q=p+1$ only the $\alpha$ toward it can
  occur, and at $q=p$ every $\beta$ points toward it.
* At $s=5$ with sizes three and two, when $q=p+1$ no $\gamma$
  can come from two triples, so use the triple-and-pair rule.
  At $q=p$ any $\gamma$ comes from two triples with palette of
  size $p$. Its sign is constant by comparison on the fixed
  subpairs. With a four-set fixed only $\alpha,\beta$ are
  possible, and $\beta$ has only one direction.
* At $s=4$ we need $q=p+1$ and three double signs. For two pairs
  use consistency, for three and one use $\delta$, and with a
  four-set fixed only two symbols are possible.
* At $s=3$, $q\le p+1$. With sizes two and one, any $\delta$
  points toward the pair. With three and zero it points toward
  the triple. At $s=2$ and $s=1$ we have $q\le p+2$ by the
  singleton bound or the pair bound. Reaching $p+6$ at two
  singletons would require $q=p+2$ and both signs of $\delta$,
  impossible since a singleton would have stayed fixed in
  the rule introducing it.

In these checks a symbol can only descend to faces whose two
ordinary palettes both contain the equal ordinary lists where it
was introduced. This also excludes smaller $q$ than those listed.

The total target has fewer than $m$ unsigned symbols by the
[final count](#total-number-of-symbols) below. The alternating
chain parity contradiction in [the three-mark argument](three-marks.md#one-extra-symbol)
finishes the proof.

## Total number of symbols

For $m\ge12$ the singleton bound $p+2=m-6$ gives at most
$m-5$ ordinary names by [palette growth](palette-growth.md#theorem).
For $m=10,11$ the [small table](palette-growth.md#two-smaller-starting-orders)
gives at most $m-4$. If equality holds, no $\delta$ can occur.

Indeed each point then belongs to at least two ordinary cores,
and a singleton with palette of size $p+1$ would give at least
three cores there. At eleven points this would leave core deficit
at most $5\cdot7-23=12$. Even nine colors with deficit at most
12 leave a gap of 16 in the small table. One can pad by two
one-site classes of deficit zero in that count.

At ten points with six colors a total core deficit at most nine
requires one singleton core, one empty core and four colors used
once each, if any point has degree at least three. In detail, with
at most one core of size below two the capacity is at most
$126+56+21+3<252$ by concentrating the remaining deficit on
cores of size at least two. With two such cores the only alternative
to the listed profile uses two singleton cores, covering at most
$252-\binom85$ sites together, and leaves at most one unit of
deficit for the remaining four colors.

In the listed profile, among the nine points other than the
singleton center at least eight are in exactly two of the four
one-site colors. Two have the same pair of colors by pigeonhole.
Deleting those points leaves the other two one-site colors and
both large colors. Indeed the color without a core covers all
but at most four sites off the center, and at the center the
singleton-core color covers all but at most eight sites by
complementation. Both kinds have more than eight available sites
after the deletion. This contradicts the bound of three names on
eight points. Thus the target always has fewer than $m$ symbols.
