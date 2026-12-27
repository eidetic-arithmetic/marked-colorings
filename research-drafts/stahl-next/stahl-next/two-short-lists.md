# Grouping short lists of holes at three marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $m\ge17$ ordinary points and three designated points $T$
with arbitrary nonnegative integer weights of total $W$.
Begin with demand $1+e(S)$ on the
five-sets, disjoint sites having disjoint palettes.

Take **two lists of at most three distinct sites each**.
Within each list of length at least two the sites share a
triple. In a list of length three some two share a four-set.
Allow one unit of loss per entry. Call a site containing $T$
a top site and write it as $T+E$ for an ordinary pair $E$.
One further unit of loss at a top site is allowed if, together
with one top entry from each list, its pair forms the three
edges of a triangle.

Use the following conditions.

* The total allowed loss $\lambda(E)$ at each top site is at
  most two, with at most six units on pairs through any point.
* At most four distinct entirely ordinary sites are on the
  lists. If four occur, there are no top losses.

Then the price is **$m-5+W$**. One mechanism behind the result
is that a single symbol can stand for a whole list. The size
of the common intersection limits the dimensions where the
two signs of the symbol can interfere.

## Ordinary lists and signs

Suppose $p+2+W$ names suffice, where $p=m-8$. Omit the
entirely ordinary sites on the lists and choose one name per
remaining ordinary site. Write $P(A)$ for the chosen names
used off $A$, $O=P(\varnothing)$. By the top demands,
$|P(E)|\le p+1+\lambda(E)$ on pairs. Hence by
[two successive deletions](sparse-growth.md#two-successive-deletions)
we have
$$
          |O|\le p+3,\qquad |P(A)|\le p+2\quad (|A|\ge2),
$$
and the last bound holds also for all but at most one singleton.

Call entries other than top sites lower entries. Group these
entries as follows, keeping separate copies if necessary.
Use one auxiliary symbol per group.

| Numbers of lower entries, larger first | Groups |
|---|---|
| At most three in total | One per entry |
| $3,1$ | Split the three into a pair sharing four points and a singleton. Take the last entry separately |
| $2,2$ | Keep the first two together. Separate the other two |
| $3,2$ | Keep the three together. Separate the other two |
| $3,3$ | Keep the first three together. Split the other three into a pair sharing four points and a singleton |

For a signed face $(A,B)$, allow a group's positive sign
when some ordinary trace $D$ of an entry in the group satisfies
$$
                      A\subseteq D,\qquad B\cap D=\varnothing .
$$
Allow the negative sign by reversal. Permissions pass to
subfaces. If both signs occur then $A$ lies in one trace
minus another, and $B$ in the reverse difference. Consequently

1. a singleton group never has both signs on a nonempty face,
2. a group sharing four points can have both signs only with
   each side of size at most one,
3. in any group both signs require sides of size at most two.
   When a side has size two at most one group can have both
   signs, by the table. When a side has size three or more
   no group can have both signs.

At most two groups can ever have both signs. We check one
detail needed at two pairs. **If both signs of some group
occur at two disjoint pairs $A,B$, at least one pair has no
top loss.** In the two last rows there is at most one top
entry, with no extra loss possible. In the $2,2$ row the
merged list has a common triple $J$ containing an ordinary
point, since its lower entries do not contain $T$. Both pairs
avoid the ordinary part of $J$, so neither carries a top
loss from this list. The other list has at most one top entry.
If there is an extra loss, the three top pairs form a triangle
and cannot contain both disjoint pairs. This proves the detail.

## Comparing the columns

Use positive ordinary names from $P(B)$ and negative ones
from $P(A)$. Use the symbol $*$ of the
[three-mark construction](three-marks.md#one-extra-symbol)
only from the following comparisons. Relabel the marks so
**at most two** entries with marked part $T-1$ are on the
lists. This is possible since there are at most six lower
entries in total.

For a four-set $X$ write $V_i(X)$ for the palette at $X+i$,
and for a triple $D$ let $K_i(D)$ be the complement of the
palette at $D+(T-i)$. At intact sites trim to the demand. For
disjoint $X,D$ with these two sites intact we have
$$
  P(D)\cup V_i(X)\subseteq K_i(D),\qquad P(X)\cap V_i(X)=\varnothing ,
  \qquad |K_i(D)|=p+1+w_i,\quad |V_i(X)|=1+w_i.
$$
When a side of a face is the exact trace of a lower entry,
a group sign is available. Thus at sizes $(4,3)$ with no group
sign, all these comparisons are intact and equal ordinary
lists have size at most $p$.

Consider two disjoint four-sets $X,Y$ with equal ordinary lists
$C$ and no group sign. All single-mark columns on both are
intact. Each four-set contains a triple $D$ with $K_1(D)$
intact. Comparing with such a triple in $Y$ gives $|C|\le p$,
and at equality
$$
                         V_1(X)=K_1(D)\setminus C .
$$
Thus keeping $Y$ fixed fixes $V_1(X)$ at equality and similarly
in reverse. Also $V_1(X)\ne V_1(Y)$ since otherwise the first
column, $V_2(X)$ and $V_3(Y)$ need $W+3$ names outside $C$
where only $W+2$ exist.

Introduce $*$ exactly at these equality pairs of four-sets,
pointing to the greater first column. Order by **more names
in $O$ first**, breaking ties by any fixed total order.
Pass signs to subfaces as usual. The sign is constant when
one four-set stays fixed.

At two disjoint triples with the same $p+1$ names and no
group sign, no comparison introducing $*$ can extend them.
Indeed all $K_i$ are intact there. The one name left out of
the common $p$-list at the two four-sets would have to occur
in every column of both by the displayed inclusions, contrary
to disjointness.

### A triple and a pair

Suppose $P(A)=P(B)=D$ has size $p+2$, with $A$ a triple
and $B$ a pair and no group sign. **Every $*$ points toward
$B$.** Take a comparison at $X,Y$ extending $A,B$, with common
ordinary list $C$ of size $p$. Every $K_i(A)$ is intact, so
$$
                 V_i(Y)=K_i(A)\setminus C\supseteq D\setminus C .
$$
In particular $V_1(Y)$ has at least two ordinary names.
The first column at $X$ avoids $C$ and also both of those names
by comparison with column two at $Y$. Since $|O|\le p+3$ it
has at most one ordinary name. Thus the order by number of
ordinary names always favors $Y$, proving the assertion.

## Filling the cells

Use the [ordinary subdivision and cone rule](ordinary-holes.md#a-separate-symbol-for-a-missing-site).
Every ordinary six-set contains a retained site. When no side
contains a retained site but one has size at least five, a
group sign occurs in just one direction, giving a cone. At
smaller faces, use a cone whenever any sign occurs in just
one direction. In particular, when checking faces with a side
of size at least three we may assume no group sign.

We make one further provision. If there is an unordered pair
of disjoint sides of sizes $3,3$ or $4,2$ with every pair
inside each side having a top loss, give that face a new
symbol pointing to one chosen side, with the reverse sign on
the reversed face. Pass the signs to subfaces. Both signs
cannot occur at a nonempty face since the two sides are
disjoint. There is **at most one** such unordered pair.
It takes six edges for two disjoint triangles or all seven
for a four-clique and a disjoint edge. The latter graph
contains no two disjoint triangles. Two different pairs of
disjoint triangles require at least eight edges, since removing
one edge from the first two triangles leaves only one way to
complete the two triangles. With six or more top losses at
most one lower entry occurs. Thus even with this symbol we
still have at most three symbols besides $*$ and $O$.

It remains to check dimensions when the positive and negative
lists of unsigned symbols agree. At total size $s$ write $q$
for the common ordinary size. As in the
[one-symbol proof](three-marks.md#one-extra-symbol), it suffices
that the common size including symbols be less than $m-s$,
since the prescribed boundary then vanishes by dimension.

* At $s=8$ equality $q=p$ already gives a cone with $*$,
  and no larger $q$ is possible. At $s=7$ we have $q\le p$
  and at most one direction of $*$.
* At $s=6$, $q=p+2$ is covered by the further provision, since
  every internal pair would need a top loss. For $q=p+1$ no
  $*$ occurs by the two-triple test or because a four-set stays
  fixed. Smaller $q$ suffice even with the symbol.
* At $s=5$ we have $q\le p+2$. At equality use the triple and
  pair argument or the fixed four-set. At $s=4$ with a side
  of size at least three, $q+1\le p+3$ suffices. With two pairs
  a double group sign requires $q\le p+1$ by the intact pair
  proved above, so again the common size is at most $p+3$.
* At $s=3$ the common size is at most $p+2+2=p+4$ since
  at most one group can have both signs. At $s=2$ use
  $q\le p+2$ even with two singletons, since at most one
  singleton has a larger list. Thus $q+3\le p+5$ suffices.
  Finally at $s=1$ we have $q+3\le p+6$.

The whole target uses at most $p+3+1+3=m-1$ unsigned symbols.
[Alternating-word parity](rainbow-pairs.md#counting-interlacing-pairs)
gives the contradiction. The ordinary coloring and stars
supply the upper bound.

## Applying the result to unit centers

In a minimum-mass saving at $n\ge20$ take five marks, or six
marks with a unit Hilton–Milner center $a$. In the latter case
set aside that center. Suppose there are two more distinct
unit centers $y,z$, leaving three marks $T$ of arbitrary
weights. Use maximal classes. At each of $y,z$ suppose a
class is available with one of the following exception lists.

* One or two exceptions.
* Three exceptions sharing a triple, two of which share a
  four-set.

**This is impossible.** In particular it applies to all
three-exception classes above triangle size by the
[cover by two four-sets](heavy.md#two-four-sets-suffice-above-triangle-size).

The chosen classes are distinct. In a class with at most three
exceptions at a point, prescribe that point and at most three
more, one from each exception, avoiding a second point. Every
extension belongs by maximality. There are more than three
extensions missing the second point.

Erase the two classes and the two units. In the six-mark case
erase also the Hilton–Milner class and the unit at $a$. We
describe how to do these erasures so that the losses satisfy
the theorem. A site through a center loses at most the mark
payment from the class at that center. All other losses are
covered by the exception lists. In the six-mark case write
$B=T+a+y+z$ and $E_i=B-i$. The additional exception $E_a$
can cost one only if both other classes serve it, since otherwise
a unit at $y$ or $z$ pays for it. If both serve it then both
belong to the [common palette](repair.md#one-exception)
$P(E_a)=P(E_y)=P(E_z)$. Thus the lists at $y,z$ include
$E_y,E_z$ respectively. The three top pairs form the required
triangle.

### Removing one ordinary exception per list

When a list includes a site entirely outside the original
marks, repair one such site as part of its erasure. Erase
the Hilton–Milner class first when present, then process $y,z$
in order. At $y$ let $E$ be the selected ordinary exception.
If it is tight, choose $u\in E$ such that $E-u+y$ is outside
the class to be erased at $z$. At most three of these five
choices can belong to it, since these are exceptions at $z$.
Take a name on $E-u+y$ outside the palette of $E$, which is
possible since the former site needs two names and the latter
has only one. Transfer $E$ as in
[ordered repair](repair.md#ordered-repair), dropping sites
through $y$ disjoint from $E$, all outside its class. When
$E$ is slack no transfer is needed. The class at $z$ is
unchanged. At $z$ use the same operation, choosing $u$ so
the selecting site avoids the at most three original exceptions
at $y$. It misses $y$, so it also avoided every drop at $y$.
Thus it still has at least two names.

In the six-mark case all recipients avoid $P(E_a)$ by
disjointness of the selecting site from $E_y$ or $E_z$.
Thus no drop consumes an extra unit at $E_a$. All drops
are paid through their own centers, and the loss lists can
be shortened by the selected entries, even if both selections
coincide.

A two-exception class whose exceptions share fewer than four
points has both exceptions ordinary by the
[two-exception result](two-exception-units.md#result).
It therefore leaves at most one entry. Every remaining list
of length two shares a triple and every list of length three
retains the required common four-set for two entries. At most
four ordinary entries remain, and equality requires both lists
to have started with three ordinary entries each. Then there
are no top losses, since in the six-mark case a class with
an ordinary exception cannot serve $E_a$.

Each top pair has cost at most two. The extra pair $yz$ when
present lies on neither list, and all lists have distinct
entries internally. Total cost at a point is at most six,
since the additional pair can increase it only at $y,z$,
each missed by its own list. This checks all conditions with
$m=n-3\ge17$ and proves the exclusion.
