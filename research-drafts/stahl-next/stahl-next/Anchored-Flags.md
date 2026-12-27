# Six units on three marked points in every rank from four onwards

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge4$, $n\ge2k$. On the $k$-sets give one name plus
$e(S)$ further names, where $e(S)$ is the sum of nonnegative
integral point weights on $S$. Disjoint sets require disjoint
palettes. If the weights have total $W\le6$ and support of size
at most three, the exact price is
$$
                             n-2k+2+W .
$$

More generally, take $k\ge6$, $n\ge2k+2$, three designated marks
and **arbitrary** weight on them. If $n-2k+1+W$ names suffice,
any choice of one name per site avoiding the marks uses at least
$n-2k+8$ distinct names.

The two extra units beyond [the local comparison](Three-Columns-Local.md#theorem)
come from restricting the ordinary sites used on each side to
those **containing** a fixed part of that side. These restrictions
depend on the face. To change them we keep a chain for each flag
of earlier faces. The comparison sign still disappears in time.

Use complementary pairs at $2k$ and the Erdős–Ko–Rado count
$W+\lceil(2k+1)/k\rceil$ at $2k+1$. At ranks
[four](four.md#theorem) and [five](three-marks.md#theorem) the
price is known for all weights on three marks.
The upper bound everywhere is an ordinary Kneser
coloring with one star per unit.

## Local rules

For the stronger assertion put $m=n-3$, $p=m-2k+2\ge1$. The
supposed budget is $p+2+W$. On the ordinary ground $U$ of size
$m$ choose the function $f$ of one name per ordinary site.
Write $O$ for its image and $P(D)$ for its image off $D$.
We will contradict $|O|\le p+8$.

Recall the [three-point comparison](Three-Units-All-Ranks.md#comparing-columns).
We have $|P(D)|\le p+1$ for $|D|\ge k-3$, by appending all marks
to $k-3$ of its points. For an ordinary $(k-1)$-set $X$ and a
$(k-2)$-set $T$ let $V_i(X)$ be the palette on $X$ with mark
$i$, trimmed to $1+w_i$, and $K_i(T)$ the complement of the
palette on $T$ with the other two marks. If $X,T$ are disjoint,
$$
 P(T)\cup V_i(X)\subseteq K_i(T),\qquad
 V_i(X)\cap P(X)=\varnothing,\qquad |K_i(T)|\le p+1+w_i .
$$
In particular $|P(X)\cap P(T)|\le p$. A $p$-set $C$ in that
intersection forces $V_i(X)=K_i(T)\setminus C$.

For disjoint $(k-1)$-sets $X,Y$ with $|P(X)\cap P(Y)|=p$,
compare the two vectors $V(X),V(Y)$ in a fixed total order.
They cannot agree. If they did, entries at different marks would
be disjoint by comparing opposite sides, requiring $W+3$ names
outside the common $p$ names. This comparison is intrinsic to the
pair. Given one side and the common $p$ names, the other vector
is fixed by using a $(k-2)$-subset of the fixed side.

## A chain for every flag

Work over $\mathbb F_2$ on the [signed faces and dual cells](rainbow-pairs.md#signed-faces-and-alternating-words)
of $U$. Keep just faces containing an alternating subsequence
of length $2k-10$ in one fixed order. Both sides then have size
at least $k-5$. Every enlargement is kept. Write $\tau$ for
reversal and $d(\eta)=m-|A|-|B|$ for $\eta=(A,B)$.
Write $\eta'\gtrdot\eta$ for one addition on either side.

An index $\gamma$ is a kept face. Use the two sides of $\gamma$
as anchors $I_\gamma,J_\gamma$ if both sizes are at most $k-4$.
Otherwise use two empty anchors. For $\eta=(A,B)\supseteq\gamma$
the positive list for this index consists of the $f(S)$ for
ordinary sites containing $I_\gamma$ and avoiding $B$.
The negative list uses $J_\gamma$ and avoids $A$.
A pair $(X,Y)\supseteq\gamma$ of disjoint $(k-1)$-sets is
tight for this index if its two lists agree and have size $p$.
The original intersection then has size exactly $p$ by the
local rules, so the comparison applies.

For a nonempty flag $\Gamma=(\gamma_0<\cdots<\gamma_h)$ and
$\eta\supseteq\gamma_h$ construct a chain $H(\Gamma,\eta)$
of dimension $D=d(\eta)+h$. Use the signed complex on $O$ and
one further symbol $*$. Permit the union of the lists in each
sign over the indices of the flag. Permit the comparison sign
of $*$ for every tight extension of $\eta$ for any of these
indices. Opposite signs of one name never form a face.
Permissions shrink on dropping an index or enlarging $\eta$.

Use vertices at $D=0$ and require
$$
 \partial H(\Gamma,\eta)=
 \sum_{\eta'\gtrdot\eta} H(\Gamma,\eta')
 +\sum_{i=0}^h H(\Gamma\setminus\gamma_i,\eta)                 \tag{1}
$$
for $D\ge1$, omitting the last sum at $h=0$. Two changes in
either order give a cycle on the right, with even augmentation
in dimension zero. All choices will commute with reversal.

When one side of $\eta$ has a site, for each index of the flag
use the ordinary label of a site in that side containing the
corresponding anchor. Break ties equivariantly. Choose the site
on a given side as a function of that side and the index alone.
Apply this at
every face above $\eta$ as well. Map the product of the
subdivided dual cell and the simplex of indices by these vertex
labels, using the ordered product triangulation. Indeed the
vertices of any product simplex have nested point faces, so
opposite labels come from disjoint sites inside its largest face.
This gives (1) by the product boundary formula and uses no $*$.

## Filling the small faces

Now both sizes are at most $k-1$. Put $a=k-1-|A|$,
$b=k-1-|B|$, so $D=p+a+b+h$. Proceed in increasing $D$.
When the ordinary lists differ, cone to an ordinary name with
just one sign. Otherwise cone to the comparison symbol if present
with only one sign. If all available symbols have both signs,
it suffices that there be fewer than $D$ symbols, giving zero
by dimension.

First suppose at least one side has size $\ge k-3$. In the
equal-list case the common ordinary size is at most $p+1$.

* For $a+b=0$ it is at most $p$, and the only possible comparison
  is intrinsic to the pair. At $h=0$ and size $p$ it is available.
* For $a+b=1$ it is at most $p$ again. When $h=0$ and the size
  is $p$, every tight extension keeps the full side and hence
  the list avoiding it. Thus the common $p$ names are fixed
  and at most one comparison sign occurs.
* For $a+b=2$, only $h=0$ and common size $p+1$ need attention.
  A full side prevents a tight extension since the list avoiding
  it stays fixed. Otherwise both sides have size $k-2$ and
  both original lists also equal the common set $D_0$.
  A tight extension would have common $p$-set $C\subset D_0$.
  Using $K_i$ at the two current sides forces the one name in
  $D_0\setminus C$ in every entry of both extended vectors.
  This violates disjointness across distinct marks.
* For $a+b\ge3$ even $p+2$ symbols are too few.

A term containing $*$ can be introduced only at $a=b=h=0$
on a tight pair. Indeed a cone on $*$ would require $D$ ordinary
names at the equal lists. No such term survives to $D=p+3$.
Trace one through the three ordinary cones to its origin on
the full $p$-set $C$. If both sides at the end of this process
of growing dimension have size at least $k-3$, both lists
there contain $C$ and have size at most $p+1$. Only two new
names are available. Otherwise $h=0$ and the sizes are
$k-1,k-4$. Tracing towards the origin, the first enlargement
is on the short side. The list avoiding the fixed side is $C$
and the other list now has at most $p+1$ names. This leaves
only one new name for the two cones still to trace.
Thus no higher chain constructed so far can use $*$ either.

## Counting after fixing part of the site

It remains to use (1) when both sides of $\eta$ have size
at most $k-4$. Every index now has its own sides as anchors. They
are nested, so each union of lists is just the list for
$\gamma_0$.

Suppose $|A|=k-4$. In the negative list every site contains
$J_{\gamma_0}$, of size $k-r$ with $r\in\{4,5\}$. On removing
this fixed part we have $r$-sets on
$$
                  N=m-(k-4)-(k-r)=p+2+r
$$
points. Each deletion there leaves at most $p+1$ names since
we now avoid $k-3$ points. Each name survives at least $N-r$
deletions by keeping one witness. Thus the negative list has
size at most
$$
             (p+1)\frac{N}{N-r}
            =p+1+\frac{r(p+1)}{p+2}<p+6 .
$$
The other orientation works identically. Since $D\ge p+6$ and
no incoming term uses $*$, fill with ordinary names alone,
by a cone or by zero.

## Two sides of size $k-5$

Here $\eta$ has minimum size so $\Gamma$ consists of $\eta$
alone. Write $D=p+8$. The ordinary lists have at most $D$
names by the global hypothesis. Unequal lists still give a cone.
At equality with $D$ names, the incoming cycle can only be
nonzero if it contains the all-positive facet.

Trace such a term from the boundary through the successive
cones, keeping the same index. After $j$ additions, the
contributing term at that enlargement needs $D-j+1$ positive
labels. The negative side cannot gain two points before the
positive side acquires a site. At the second negative addition
we would have $j\le6$ and at most $p+1$ positive names.

Consequently a first site must occur on the positive side,
after five positive and $l\le1$ negative additions. At this
cell the required all-positive term of the subdivision has
$p+4-l$ distinct labels. On its flag all further additions
are positive since a negative addition would repeat the label.
The first $p+2$ labels therefore avoid the negative side and
the last $2-l$ points added. This deletes $k-3$ points,
contradicting the bound $p+1$. Thus the boundary is zero.
This finishes the construction.

## Cancelling the changes of anchor

For each kept face $\sigma$ put
$$
 F_\sigma=\sum_{\sigma=\gamma_0\lessdot\cdots\lessdot\gamma_h=\eta}
                    H((\gamma_0,\ldots,\gamma_h),\eta),
$$
including the flag of length one and all possible endpoints.
Every summand has dimension $d(\sigma)$. In (1) the first
sum cancels deletion of the last index from the longer flags.
Interior deletions cancel by the two orders of making two
additions. Deleting the first index leaves exactly
$$
                  \partial F_\sigma=\sum_{\rho\gtrdot\sigma} F_\rho .
$$
The top chains at $d(\sigma)=p+8$ are zero since $*$ is absent
in that dimension and $|O|\le p+8$. In dimension zero each
chain is a vertex. This contradicts [alternating parity on the window](Alternating-Window.md#keep-only-faces-containing-a-long-alternating-subsequence).
Consequently $|O|\ge p+9=n-2k+8$, proving both assertions.
