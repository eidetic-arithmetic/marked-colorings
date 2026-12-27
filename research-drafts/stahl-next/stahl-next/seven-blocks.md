# Seven chosen centers on eleven unit marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The configurations

In a minimum-mass saving at $n\ge16$ take eleven unit marks,
seven of them centering maximal Hilton–Milner classes $H_x$.
Write $Y$ for the other four marks. Group the centers by their
blocks $B_x$ of size six, writing $E_x=B_x-x$.

* Suppose different blocks omit one another's centers.
  **Neither $2+5$ nor $2+2+3$ can be the group sizes.**
* Suppose two blocks meet at just one point $b$, a center in
  the second group. Write $s,r$ for the group sizes in order.
  Then **$(2,5)$ is impossible**. For $(1,6)$ or $(5,2)$
  assume $n\ge20$ and at each of at least two points of $Y$
  a class has all exceptions there through a four-set. In the
  $(1,6)$ case also assume two copies of the first group's
  Hilton–Milner class. **Both cases are impossible** under
  these conditions.

By [exchange](repair.md#one-exception), each block has a
common palette at all six of its five-sets. Erase the seven
classes with their units. As in the
[group argument](sink-blocks.md#which-blocks-leave-a-loss)
the losses to allow are one at each $E_x$, except that the
whole first group in the second assertion is free. Indeed
$H_b$ misses every such $E_x$ through $b$, since its own
exception lies entirely outside the first block.

## Restoring the four-mark comparisons

For $2+5$ there are possible losses at $Y+a,Y+b$ for the
pair of centers $a,b$, and in one single-mark column on the
four-sets inside the group of five. Recover the ordinary
singleton bounds exactly as in
[a pair and a triple](nine-centers.md#a-pair-and-a-triple).
The ordinary sites using at most one of $a,b$ still have the
required choices, since the group of five can serve them
only through their own centers. Its five exceptions involve a
mark. Its classes missed both $Y+a,Y+b$, and cannot serve
$Y+v$ off their own centers. Thus the two-column argument
still gives the bound after deleting $a$ or $b$. Every other
ordinary deletion has the bound from $Y+v$ directly.
Apply [shortening column two](nine-centers.md#shortening-column-two)
with the single-mark losses. As in the
[return to four marks](two-hm.md#returning-to-four-marks)
the sites through all four marks are needed only for the
singleton bounds. In the cycle step a stable site disjoint
from one of them is ordinary and already has a name in the
specified list.

For $2+2+3$ use [both pairs](two-blocks.md#erasing-both-pairs)
instead. Again their ordinary systems have the required
demands and deletion bounds, since the three further
exceptions have three marks. The losses left for the
comparisons are on the three pairs inside the group of three,
extended by the same three marks. At the fourth mark there
is an extra name on four-sets meeting the group exactly
once, since the group's classes missed every such site.
The [triangle argument](triangle-omissions.md#the-boundary-comparison)
now applies with the same convention about the top sites.

In the case $(2,5)$ with a shared point, only the five
single-mark losses remain, so shortening column two suffices
directly.

## A four-set at a further unit

In the last two cases choose $y\in Y$ and a maximal class $F$
with all exceptions through a four-set $Q$ missing $y$.
Consider the site $Q+y$ before erasing anything. If any
choice gives a site different from every chosen exception,
go directly to the last argument.

### If this is an exception of a chosen class

Suppose $Q+y=E_x$. Then $F$ serves $E_x$ and hence also
$Q+x$ by exchange. In fact $F$ can become a Hilton–Milner
class at $y$ using just $H_x$ for transfers. Give $H_x$
every other exception $Q+v$ of $F$. Every member of $H_x$
off $y$ meets $Q$, by the description of $H_x$. Thus all
drops are through $y$ and disjoint from an addition. They
are outside $F$ and meet $Q+x$, since $H_x$ serves $Q+x$.
Replacing $F$ by the full Hilton–Milner class with exception
$Q+x$ pays every drop and preserves all old members through
$y$. The original exception $Q+y$ of $H_x$ itself stays.
This is [moving the center](moving-hm.md#transferring-the-other-exceptions).

In $(1,6)$ only the first group's center $x$ has $y$ in its
block. A copy of $H_x$ remains, giving eight distinct unit
centers, contrary to [the three-mark bound](sink-blocks.md#result).
In $(5,2)$ only the second group's block contains $y$.
If $x=b$, the move gives $2+5$ with neither group using the
other's centers, already excluded. If this move is available
for no such $x=b$, the selecting sites at two different
available units both equal the exception at the other center
$x$. Move from $x$ to one of those units $y$. The second group
is now $b,y$ and the first group's block still contains $b$.
The class at the other available unit is unchanged by this
move. Its selecting site $E_x$ no longer equals a chosen
exception. Use the following argument on the new seven
centers.

### When no chosen exception equals the site

Keep just the [surviving exceptions](repair.md#keeping-the-surviving-exceptions)
of $F$ after processing the other names at $Q+y$. The chosen
Hilton–Milner classes remain unchanged. Indeed one used for
a transfer must have its center in $Q$. Thus it could drop
only its exceptional site, leaving a star. A star is impossible
in the resulting saving by minimality. With no drops, maximality
prevents any additions.

All survivors are $Q+v$ with $v$ a mark and the same full
palette there as at $Q+y$ by
[ordered repair](repair.md#exceptions-through-a-common-trace)
and equality of weights. These equalities persist after
the transfers since the sites meet every addition.
If $v$ is a chosen center, $H_v$ misses $Q+y$ and hence
$Q+v$. The unit at $v$ pays for this exception when we erase
all eight units and classes. Such a survivor cannot be a
chosen exception $E_i$, since then $H_i$ would serve $Q+y$
off $i$. Hence payments for the earlier exceptions are
unaffected.

Write $T=Y-y$. We allow losses at
$$
                              Q+t,\qquad t\in T\setminus Q,
$$
and the exceptions of the second group. In $(5,2)$ the
latter are two top sites on $T$. These two lists satisfy
[the two-list theorem](two-short-lists.md#theorem) at
$m=n-3\ge17$. There are at most three top losses in total,
since the first list can contribute at most one. This gives
the contradiction.

In $(1,6)$ the six exceptional sites of the second group
are ordinary five-sets inside a six-set. Use the
[three-mark group proof](sink-blocks.md#a-price-with-losses-inside-disjoint-groups)
with a symbol for this group, and a second symbol for the
single ordinary trace $Q\setminus T$ of the additional
losses if present. This second symbol never has both signs
on a nonempty face. A top loss requires $|T\setminus Q|=1$,
so there is at most one. If $|T\setminus Q|=2$ the losses
are on one triple. The [growth table](sparse-growth.md#omitting-everything-inside-six-points)
off a singleton gives at most $p+3$ names with $p=m-8$,
and at most $p+2$ outside the possibly damaged pair. On the
whole ground this gives at most $p+4$. At a four-set there
is always a triple with $K_1$ intact, since at most one
triple has any damage. No triple has all its pairs damaged.
The column comparisons and all the dimension checks therefore
hold with the same bounds, a contradiction.
