# A complete fold at one matched pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Reversible folds](Reversible-Folds.md#a-single-pair) · [Common clocks](Clock-Folds.md)

## All moving errors can be folded at once

Let $f$ be a binary list on the middle Johnson layer with
edge Hamming distance at most $b=2s+1$. Fix any pair and
restrict to states choosing one of its points, so the domain
is one bit times the Johnson layer on the other points.
Designate any $s$ distinct labels at each point of the pair,
all disjoint. Write $e$ for their discrepancies with fixed
signed point indicators, $H$ for all remaining labels.
Write $x'$ for the flip of the specified pair.

There is a common random map $\Phi$, moving each state
only by this flip, with all of the following properties.

* On a fiber with $e(x)=e(x')$ it is the identity. On
  **every** other fiber it sends both states to a common
  endpoint, with the two possible endpoints equally likely.
* If the original labels are opposite at complements,
  $\Phi$ commutes with complementation in every realization.
* The output $H\circ\Phi$ has Hamming distance at most one
  on the pair flip in every realization, with zero distance
  whenever any moving error changes. On each transverse
  edge $xy$ it satisfies
  $$
      \mathbb E\big[D(H(\Phi x),H(\Phi y))+
             D(H(\Phi x'),H(\Phi y'))\big]\le 2b.               \tag{1}
  $$

Thus one can eliminate the stopping probability in the
one-pair reversible argument for an original Johnson list.
The extra ingredient is the common neighbor of each square,
used precisely in the case where the estimate from the
number of moving errors misses the budget.

## Priority and the transverse cost

Choose a uniformly random order of the $2s$ designations,
and an independent fair bit for each. On a fiber let $A$
consist of the designations whose errors differ between
the two ends. When $A$ is nonempty take its first name,
and choose the endpoint whose error on this name equals
its fair bit. When $A$ is empty do nothing. This gives
the first two assertions. Since the designations change
$2s-|A|$ times on the flip, the distance in $H$ on that
fiber before the operation is at most $1+|A|$. This proves
the assertion on the flip itself.

Fix a transverse edge $xy$ and write $A,B$ for the two
sets of changing errors on the fibers of $x,y$. Put
$$
     u=|A\cup B|,\quad
     r=\#\{c\in A\cap B:e_c(x)\ne e_c(y)\},\quad
     m=r+\tfrac12 |A\mathbin{\triangle} B|.
$$
Write $v$ for the number of discrepancies between $e(x)$
and $e(y)$ outside $A\cup B$. The mean of the two
transverse distances in $H$ before the operation is at most
$b-m-v$. There is nothing to prove when $u=0$.

Let $d_0$ be that mean and $d_1$ the mean of the two
diagonal distances in $H$. The expected new mean is
$$
                        d_0+\frac m u(d_1-d_0).                \tag{2}
$$
Indeed if the first element of the union belongs to both
sets, the two fibers select corresponding or opposite ends
according as their error on this name agrees or differs
across $xy$. If the first element belongs to just one set,
the mean is $(d_0+d_1)/2$, by independent fair choices
when both sets are nonempty and by averaging the two
transverse edges when one set is empty.

Each bit contributes zero to $d_1-d_0$ unless it changes
on both fibers. In that case it contributes $1$ if it
agrees across $xy$ and $-1$ otherwise. In particular
$$
                  d_1-d_0\le 1+\min(|A|,|B|).
$$
If $d_1-d_0\le u$, (2) is at most $b$, as required. In
the remaining case necessarily $A=B$, $d_1-d_0=u+1$,
and both fibers change exactly the same $u+1$ bits of
$H$, all agreeing across $xy$. Consequently the two
transverse distances in $H$ are equal, so $d_0$ is integral.
Here $m=r$ is integral too. Since $r/u\le1$, (2) causes
no problem if $v>0$, $r=0$, or $d_0\le b-r-1$.

## The last square

It remains to exclude $v=0$, $r>0$, $d_0=b-r$ in that
case. In the full palette both fiber distances equal
$(2s-u)+(u+1)=b$, and both transverse distances equal
$r+d_0=b$. Moreover the full change sets in the two
directions are disjoint. Indeed the designated names in
$A$ stay fixed on the fiber flip and all other designated
names stay fixed on the transverse edges since $v=0$.
For $H$ the claim was just proved.

Both diagonal distances of the full palette are now $2b$.
The Johnson layer has a state adjacent to all four corners,
obtained by taking both points of the specified pair and
neither point of the transverse exchange, with the common
choices elsewhere. By the triangle inequality the list
there must have distance exactly $b$ to all four corner
lists. Two consecutive corners are at odd distance $b$
from one another, so their distances to any fixed list
have opposite parities. This contradiction proves (1).

The argument uses integer distances in the original list and
the off-product Johnson neighbor. It gives no such conclusion
for arbitrary weighted lists after earlier averaging.
