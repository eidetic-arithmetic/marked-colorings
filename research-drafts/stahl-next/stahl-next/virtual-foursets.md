# Ordinary four-sets and one exceptional point

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $m\ge10$ ordinary points and four further points of
nonnegative integral weights of sum $W$. Let $\mathcal Q$
be any family of ordinary four-sets. Require $1+e(S)$ names
on five-sets, with the following exception. For each $Q\in\mathcal Q$
require only **one common name $h_Q$ on its four marked
extensions** $Q+i$. Require disjoint palettes at disjoint sites.

Choose one name per ordinary five-set. Suppose the $h_Q$ occur
among these choices. Count them also at the four-sets $Q$
themselves when computing the names seen after a point deletion.
Assume **at most $m-6$ names remain after each deletion, with
one point $x$ allowed $m-5$**. Then the price is at least
**$m-4+W$**.

In particular this price holds with just one exceptional four-set
$Q$ if $h_Q$ occurs on some ordinary $Q+x$. Indeed in a saving
the deletion bound $m-6$ holds for the actual choices, by the
opposite site with all four marks. Adding the name at $Q$
can only affect deletion of $x$. More generally this works for
arbitrarily many $Q$ with the same name and common choice of $x$
outside every $Q$, when that name occurs at every $Q+x$.

## Ordinary lists

Suppose $p+3+W$ names suffice, $p=m-8$. Write $O$ for the names
on ordinary five-sets after choosing. Use the
[four-mark notation](four-marks.md#what-remains-to-fill), including
the names on the virtual ordinary sites $Q$ in $P(A)$ whenever
$Q$ avoids $A$. All singleton lists other than possibly that of
$x$ have size at most $p+2$, so this also holds for every set
of size at least two.

Every actual palette at a trace of size at least two avoids
$P$ of the trace. For a virtual name this follows by choosing
one of the four marked extensions with a mark absent from the
given site. Two disjoint virtual sites use different names since
we can extend them with different marks. In particular
$$
       h_Q\notin P(Q),\qquad h_Q\in P(B)\quad(B\cap Q=\varnothing).
$$
Thus **no comparison at equal lists can have a side $Q$**.

Use [the signs](four-signs.md#a-sign-at-two-four-sets) and
[local replacement](four-palettes.md#local-replacement-at-two-pairs).
Here are the details of the transfer.

* The original subdivision on nonsmall faces uses just the
  ordinary five-sets. The enlarged lists contain their images
  and still shrink under extension. All uses of marked sites at
  pairs and triples retain their actual sizes and their avoidance
  of the enlarged lists.
* Every four-set at which $\alpha$ is introduced has full
  columns, as do all fixed and varying four-sets in the
  comparison rules. The exclusion of equal lists of size $p+2$
  at four and two holds directly at a virtual four-set, and by
  the original count otherwise.
* The replacement at two pairs uses only full columns at the
  comparisons. No addition can reach a face with a fixed
  four-set $Q\in\mathcal Q$, since it would have to come from
  a comparison at $Q$. Thus the exclusion at four and two
  holds for the replacement as well. All the cone and
  dimension checks on proper extensions are unchanged.

At two singleton sides the common list still has size at most
$p+2$. At one singleton opposite the empty set the only new
case would have both lists of size $p+3$. Reaching the dual
dimension $m-1=p+7$ with equal signed lists would require both
signs of $\delta$, impossible since the singleton cannot stay
fixed as the singleton in a rule with list of size $p+1$.

It follows also that $|O|\ge p+3$. Otherwise the exceptional
allowance is unnecessary, and we can take a distinguished
$p+2$-list containing $O$ in the
[pair versus singleton argument](four-palettes.md#the-pair-opposite-a-singleton).
As usual [palette growth](palette-growth.md#theorem), applied to
the actual five-set choices, gives $|O|\le p+3$ for $m\ge12$
and $|O|\le p+4$ for $m=10,11$.

## Correcting the boundary at one point

Use [the boundary calculation](four-cores.md#the-remaining-boundaries)
with arbitrary comparison orders, including the freedom to choose
a separate order of pair-palette tuples for each $p+1$-list.
Write $v(E,b)$ for the coefficient there called $x(E,b)$, so
the error is $v(E,b)Z_D$ at a pair opposite a singleton with
$$
                  P(E)=P(\{b\})=D,\qquad |D|=p+2 .
$$
Use zero for every other coefficient. As there, put
$t_{ij}=\sum_{k\ne i,j}v(\{i,k\},j)$ for $i\ne j$.
Then $\sum_{i\ne j}t_{ij}=0$ for each $j$. For $i,j\ne x$
we have $t_{ij}=t_{ji}$. Indeed nonzero terms require equal
singleton lists $D$, and then the same dimension and boundary
calculation at two singletons applies. In particular within
each group of ordinary points $j\ne x$ with list $D$,
$$
                        \sum_j t_{xj}=0 .                       \tag{1}
$$
This follows by summing the column sums and cancelling the
symmetric terms inside the group.

If $|P(\{x\})|\le p+2$, use the original corrections. Otherwise
write $D_x=P(\{x\})$ of size $p+3$. We give all corrections
in this case. Coning on a signed vertex is denoted by $*$.

* For each $D$ choose $z_D\in O\setminus D$, using the unique
  name of $D_x\setminus D$ whenever $D\subset D_x$.
  At $(E,\varnothing)$ with $P(E)=D$ add
  $(\sum_b v(E,b))((+z_D)*Z_D)$ to the required boundary.
* At $(\{x\},\{j\})$ with $P(\{j\})=D$ add
  $t_{xj}((-z_D)*Z_D)$. Indeed $t_{jx}=0$ and a nonzero
  coefficient requires $D\subset D_x$.
  Use the opposite corrections at reversed cells throughout.

These cones are permitted whenever needed since the signs of
the error cycle descend from a nonzero term. They cancel the
boundary errors at size two, and the corrected cycles fill by
coning when the lists differ or by the original dimension test.
At $(\{i\},\varnothing)$ for $i\ne x$, the pure-pair corrections
have coefficient $\sum_{j\ne i}t_{ij}=t_{xi}$ by symmetry away
from $x$ and the column sum at $i$. The mixed correction
cancels them on the very same positive cone. At
$(\{x\},\varnothing)$ each kind of cone has coefficient zero
separately for each $D$ by (1). Thus there is no further error.

### Counting

Use the [alternating count](four-cores.md#the-parity-retained-by-each-group)
in a point order starting with $x$. The pure-pair corrections
never contribute. The new mixed corrections contribute zero in
total by (1), since all the ordered pairs $(\{x\},\{j\})$
alternate from positive and have the same correction chain for
each $D$ up to its coefficient. The contribution of the original
errors is $\sum_{i<j}t_{ij}$, again with the terms at $i=x$
summing to zero.

The final count vanishes as before. For $|O|=p+4$ use
[the small-order argument](four-cores.md#when-the-number-of-symbols-equals-the-order)
on the actual choices. At most one singleton $b$ has enlarged
list of size at most $p+1$. If $\delta$ occurs, choose the name
omitted at $b$ in that facet argument different from the single
name missing at $x$ if $x$ has an oversized list. There are
at least three choices at $b$. Thus the opposite facet is still
excluded even at $x$.

Consequently the sum over $i<j$ with $i,j\ne x$ must be odd.
It remains to fill the cells with $v(E,b)$ potentially nonzero
for which some $u\in E$ and a pair $J$ satisfy
$$
       b,u\ne x,\qquad b\in J,\qquad u\notin J,\qquad P(J)=D.
                                                               \tag{2}
$$
Indeed a symmetric nonzero $t_{ub}=t_{bu}$ away from $x$
would supply exactly such an $E,J$.

## The order for overlapping pairs of missing names

The [triangle and further pair](four-marks.md#a-triangle-and-a-further-pair)
still works under (2). Use the specified $u$ on the path, which
is possible since $u\notin J$. Any virtual four-set with
$h_Q\notin D$ contains $b,u$ by their singleton lists, so
it is unstable. All other four-sets missing $D$ in a column
are subject to the ordinary argument with full columns.

Use the [final comparison](four-marks.md#a-triple-opposite-a-pair).
Every four-set supplying a comparison is full. The only change
needed is in the orders for $|O|=p+4$. For each $D$ arising
in (2), set $G=O\setminus D$, a pair of names. If $D_x$ has
size $p+3$, put the single name in $O\setminus D_x$ highest
among ordinary names. Otherwise choose any highest ordinary name.
As before all nonordinary names come first.

**The pairs $G$ avoiding the highest name are disjoint for
distinct $D$.** Indeed each such $D$ must be left by at least
three distinct singleton deletions. This holds for the two
points of $E$ and $b$, since an oversized singleton on $E$
would force the highest name into $G$. A name absent for six
different deletions is impossible on an ordinary five-set.

For a $p+1$-list $D'$ at two triples there are three ordinary
names outside $D'$. Give $\beta$ priority to absence of the
following names in $H$, in the stated order, breaking further
ties arbitrarily by the tuples.

* If the three include the highest ordinary name, test the
  lowest of the three first, then the highest.
* Otherwise at most one eligible pair $G$ lies in the three.
  If it exists, test the name outside $G$ first, then the lower
  member of $G$. If none exists use any order.

To check the order, suppose a $\gamma$ at a triple and a pair
points the wrong way. Use the notation $D'=D-\{a\},L,R,A,B$
of that comparison. Through (4) there, $L$ beats $R$ by
exchanging one name for a higher name $z\in G$ that is not
the highest ordinary name. We have $a\in R\subseteq H(B)$.
If $a\in H(A)$ then (5) there gives $L\subseteq H(A)$
and $R\not\subseteq H(A)$. Thus in this case the displaced
name belongs to $H(B)\setminus H(A)$ and differs from $a$.

In the first rule $z$ must be the middle of the three, so
the displaced name is the lowest and $a$ is either the lowest
or the highest. The first test favors $A$ if the lowest is
absent there. Otherwise $a$ must be the highest and absent
at $A$, so the second test favors $A$. In the second rule
the first test is $a$ itself. If this ties, the displaced
name must be the lower member of $G$, giving the same result
at the second test. Both contradict the necessary $\beta$ toward
$B$. This completes the comparison.

The [last change of chains](four-marks.md#removing-the-signs-from-two-triples)
now fills (2). This contradicts the odd count and proves the theorem.

## No four ordinary leaves at a fifth mark

In a saving for $1+e(S)$ at five marked points on $n\ge14$,
fix a unit mark $x$. **No color has all its members off $x$
containing a fixed ordinary four-set $Q$.** In
particular, four transversal pairs from $x$ to distinct
ordinary points are impossible in a single class.

Otherwise use [ordered repair](two-columns.md#theorem) to
erase the color and the unit mark. Zero, one and two surviving
exceptions have already been excluded there. If there are three,
each retains a common name from $Q+x$, which keeps that name
as well. This contradicts [one intact column](one-column.md#theorem).
With four survivors use the theorem above, with the same common
name. In each case the ground still has $n$ points and the
remaining palette is one short of the four-mark price.
