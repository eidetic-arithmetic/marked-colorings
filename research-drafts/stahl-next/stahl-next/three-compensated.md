# Three marks with extra names opposite each shortfall

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $m\ge13$ ordinary points $U$, three marked points $1,2,3$
with arbitrary nonnegative integer weights $w_i$ of sum $W$,
and disjoint sets $H,Z\subset U$ of sizes four and three.
Require disjoint palettes at disjoint five-sets. Start with
demand $1+e(S)$ and make **all** the following changes.

* For sites with two marks, index by the **absent** mark $i$
  and the ordinary triple $D$. Require column three only at $Z$.
  Require columns one and two everywhere except at $Z$, with
  up to three further exceptions. Each further exception
  deletes just one of these columns at a distinct triple of $H$.
* Omit $X+3$ at four-sets $X$ containing $Z$.
* On sites with all three marks and an ordinary pair allow at most
  three units of loss in total, at most two at any pair.
* Allow the shortfalls below at the other sites with one mark.

Choose one name on each ordinary site. For each shortfall of
$\delta>0$ at a required $Q+t$ with $t$ a mark, require
$Q\subseteq U\setminus H$ and a nonempty $J\subseteq H$
with the following properties.

1. For each $i\in J$ the choice on $Q+i$ occurs at $Q+t$.
2. Every required site with one or two marks containing $J$
   and disjoint from $Q+t$ has at least $\delta$ names **above**
   its ordinary marked demand.

Then at least **$m-5+W$ names** are needed. The conditions on
the shortfalls are supplied by
[simultaneous repair](joint-repair.md#extra-names-opposite-a-shortfall).

## Comparing opposite sites

Use the [three-mark proof](three-marks.md#what-is-needed-from-the-marked-sites).
Suppose $p+2+W$ names suffice, with $p=m-8$. Write $P(A)$ for
the ordinary names chosen off $A$, $V_i(X)$ for the names at
$X+i$, and $K_i(D)$ for the complement of the names at $D$
extended by the two marks other than $i$. Keep the full
palettes on required sites. For disjoint $X,D$, a four-set and
a triple, a comparison in a required column gives
$$
 P(D)\cup V_i(X)\subseteq K_i(D),\qquad
 V_i(X)\cap P(X)=\varnothing.
$$

Suppose $P(X)=P(D)=C$. We have a required comparison with
$i\in\{1,2\}$ unless $D=Z$, when we can take $i=3$ since $X$
avoids $Z$. If $V_i(X)$ has a shortfall, **$D$ contains its
whole set $J$**. Indeed the choice on $X+j$ for $j\in J$
is absent from $P(X)$ by disjointness from $X+i$, so also
absent from $P(D)$. Thus $D$ meets $X+j$.
The extra demand at the opposite site reduces the size bound
on $K_i(D)$ by at least the same amount as the shortfall.
Consequently
$$
                     |C|\le |K_i(D)|-|V_i(X)|\le p.
$$

Consider two disjoint four-sets $X,Y$ with equal lists $C$ of
size **at least $p$**. If a required column $t$ at $X$ falls
short, the same ordinary choice argument puts $J$ inside $Y$.
Take $i\in\{1,2\}$ different from $t$. Then $Y+i$ has at least
$w_i+2$ names. Choose a triple $D$ of $X$ different from $Z$.
Since $X$ avoids $H$, $K_i(D)$ is intact. It must contain $C$
and the disjoint $V_i(Y)$, impossible since its size is at most
$p+1+w_i$.

Thus **neither four-set has a shortfall in any required column**.
Every four-set contains a triple with $K_1$ intact. Indeed at
most three triples of $H$ are damaged, and no four-set can
contain both $Z$ and a triple of $H$. Comparing against such
a triple on either side gives $|C|=p$. Moreover
$$
                         V_1(X)=K_1(D)\setminus C
$$
for every such triple $D$ in $Y$, since both sides have the
same size. Keeping $Y$ fixed fixes the first column at $X$.
The symmetric assertion also holds.

## Signs and triples

Compare the two first columns to give the sign on a tight
pair. They differ by [the single-column argument](thin-three.md#comparing-just-one-column).
Indeed if they agree, use the first column on either side,
column two on one side and column three on the other, choosing
the latter side to avoid containing $Z$. Their names are
pairwise disjoint and need $W+3$ names outside $C$, one too many.
The sign is constant when either side stays fixed.

Suppose disjoint triples $A,B$ with a common list of size
$p+1$ extend to a tight pair $X,Y$ with common list $C$ of
size $p$. The single additional name is forced in $V_i(Y)$
whenever this column and $K_i(A)$ are required. Indeed both
$P(A)$ and $V_i(Y)$ lie inside $K_i(A)$, and the latter
column avoids $C$. Similarly use $B$ opposite $X$.
We can force the name at **different marks** across $X,Y$.

* If $A=Z$, use $i=3$ opposite $A$ and either available
  $i\in\{1,2\}$ opposite $B$. Likewise if $B=Z$.
* Otherwise each triple has at least one of columns one and
  two intact, and one has both since they cannot both lie in $H$.

This contradicts disjointness, completing the three comparisons.

## Bounds on ordinary names

Write $\lambda(E)$ for the allowed loss at the site with
all three marks and ordinary pair $E$. Then
$$
                |P(E)|\le p+1+\lambda(E),\qquad
                \sum_E\lambda(E)\le3,\quad \lambda(E)\le2.
$$
In particular every four-set contains an intact pair.
Two disjoint triples cannot both have all their pairs damaged.
These bounds suffice in the
[one-symbol construction](three-marks.md#one-extra-symbol).

* At total sizes eight and seven we have verified all the
  comparisons. At size six any common list has size at most
  $p+1$ by an intact pair, and the exclusion at two triples
  was proved above.
* At size five there is still an intact pair on at least one
  side. At size four one side with at least two points has a
  pair losing at most one, since two double losses are impossible.
  At size three use the bound $p+3$ for any pair. In every
  case adding the one symbol gives strictly less than the
  cell dimension for equal lists.

For completeness put $N=m-1\ge12$. After deleting a single
point $v$, the $N$ further singleton deletions leave at most
$N-6$ names each with at most three extra in total. Suppose
$r=N-6+t$ names occur before these further deletions, $t\ge4$.
The [core count](palette-growth.md#common-points-of-a-color)
gives at least
$$
                   (tN-3-2r)/3\ge t+4
$$
cores of size at least three. Delete a point losing $h\ge t$
names, possible by averaging. If necessary suppress $t+4-h$
more of these cores by consecutive pairs, at most four as in
that proof. This leaves at most $N-10$ names on the stable
five-sets of $N-1$ points, a contradiction.

Thus $|P(\{v\})|\le m-4$ everywhere, and outside the at most
six endpoints of the pairs with losses,
[palette growth](palette-growth.md#theorem) gives $m-6$.
If $r\ge m-1$ names occur on the full ground, their total
core deficit, summing five minus each core size, is at most
$$
                         5r-m(r-m+6)+12\le7 .
$$
Larger $r$ gives a negative allowance. At $r=m-1$ at most
seven names occur more than once. If every core has size at
least two, the capacity is at most $7\binom{m-2}3+m-1$.
Otherwise the one smaller core uses at least four units of
deficit. By Erdős–Ko–Rado the capacity is at most
$\binom{m-1}4+3\binom{m-2}3+m-1$. Both bounds are below
$\binom m5$ for $m\ge13$.
Hence at most $m-2$ names occur. This verifies the last two
bounds for the one-symbol construction and its alternating
count proves the theorem.
