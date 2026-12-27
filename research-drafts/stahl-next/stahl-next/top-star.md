# A star of top losses and three further sites

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On five-sets take three marked points $T$ of arbitrary nonnegative
integral weights totaling $W$ and $m\ge17$ ordinary points.
For demand $1+e(S)$ the price remains **$m-5+W$** after allowing

* one loss at each $T+v+u$ for a fixed ordinary $v$ and every
  other ordinary $u$,
* one further loss at each of at most three distinct arbitrary sites.

At $m=16$ the result holds if the further sites are ordinary.
The ordinary coloring and stars give the upper bound.

## Ignoring one deletion

Suppose $p+2+W$ names suffice, $p=m-8$. Omit the damaged
ordinary sites and choose one name per remaining ordinary site.
Write $P(A)$ for the names used off $A$ and $O=P(\varnothing)$.
For an ordinary pair $E$,
$$
 |P(E)|\le p+1+\lambda(E)
$$
where $\lambda$ counts the allowed losses at $T+E$.

Off any point other than $v$ the sum of excesses above $p+1$
after one more deletion is at most four. Thus
[palette growth with omissions](sparse-growth.md#theorem)
on $N=m-1$ points gives at most $m-6$ names. For $N=15$
we only need excess at most one. The same proof works as
follows. With $r=N-6+t$ names and $H$ cores of size at least
three, $3H\ge (t-2)N+12-2t-1$. For $t\ge3$ this gives
$H\ge t+4$, so the point deletion and suppression of at most
four further cores and three holes applies. For $t=2$ we have
$H\ge3$. Five large cores or four and a pair can be suppressed
before the three holes as in that proof. Four without a pair
give core sum at most $20+N-8<2N-1$. With three, one has
size at least four by the excess of at least seven over size
two, and at least two further pairs exist since
$15+2+N-8<2N-1$. Prescribe two pairs, two triples and a
four-set, then the three holes.

On the whole ground write $|O|=m-6+t$. For $t\ge2$ the core
sum is at least $t(m-1)$ from the deletions other than $v$.
Thus $3H\ge(t-2)m+12-3t$. For $t\ge3$ this gives $H\ge t+4$
and we can delete any point other than $v$ and suppress at
most four more cores and the holes. For $t=2$ the total
positive deletion excess is at most two, even counting $v$,
so [sparse growth](sparse-growth.md#theorem) excludes it.
Consequently $|O|\le p+3$.

## Signs

Use the [three-mark dual cells](three-marks.md#one-extra-symbol)
and one [separate symbol](ordinary-holes.md#a-separate-symbol-for-a-missing-site)
per further site with fewer than three marks. This takes at
most $p+3+1+3=m-1$ symbols. A separate sign gives a cone.
Every six-set contains a retained ordinary site, so after the
ordinary subdivision and cone steps both sides have size at
most four. Without a separate sign all columns at an exact
triple or four-set side are intact. Each four-set contains
a triple intact in the first two-mark column.

Use [the first-column comparison](two-short-lists.md#comparing-the-columns)
with more names in $O$ preferred. At total sizes eight and
seven the usual checks apply. At size six there is an intact
pair inside one side. Indeed two disjoint triangles or a
four-clique and a disjoint edge require at least four edges
outside a star. Thus equal ordinary lists have size at most
$p+1$, and at equality two triples cannot extend to a comparison,
while a four-set fixes the sign if a comparison exists.

At size five the common size is at most $p+2$ since at least
one internal pair lies outside the star. A four-set fixes the
sign. For a triple opposite a pair at equality,
[every comparison favors the pair](two-short-lists.md#a-triple-and-a-pair)
by $|O|\le p+3$. At size four any internal pair gives at most
$p+3$ ordinary names, and we need at most $p+2$ to allow both
signs of the comparison symbol. For two pairs one lies outside
the star, and any triple contains such a pair as well. At
smaller sizes $|O|+1\le p+4$ suffices. Thus whenever no cone
is available the common size including the comparison symbol
is strictly below the dual dimension. This gives the usual
[alternating contradiction](rainbow-pairs.md#counting-interlacing-pairs).
