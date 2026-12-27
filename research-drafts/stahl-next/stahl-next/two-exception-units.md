# Two exceptions at a unit

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Consider a minimum-mass saving for demand $1+e(S)$ on five-sets
at $n\ge17$. The following statements hold for maximal classes.

* With five marks, **at most one unit** centers a class with
  exactly two exceptions.
* With six marks including a unit Hilton–Milner center $a$,
  take the other units $y$. Among classes with exactly two
  exceptions at $y$, exclude those where the exceptions have
  four points in common. Again **at most one such unit** can
  occur.

In either assertion both exceptions at the unit must be
**entirely ordinary**. The other weights can be arbitrary.

Here a center is a point of the class ground and exceptions
are the members missing it. A class with two exceptions cannot
have two different such centers. Indeed through the first
center and a common point of the two exceptions every site
belongs to the class by maximality. If the common point is the
second center and there is no other common point, use the first
center and one point in each of the differences instead.
There are more than two sites missing the second center.

## Four marks and one lost site

We use the four-mark price with one site meeting the four
marks $T$ allowed to lose one name. With one, two or three
points of $T$ on that site use respectively
[shortening column two](nine-centers.md#shortening-column-two),
[omitting a pair](missing-pair.md#theorem) or
[omitting two sites](two-omissions.md#theorem).
For all four use the [exceptional ordinary point](virtual-foursets.md#theorem)
with no virtual sites. In fact in a saving, writing $m=n-4$,
ordinary deletion of the point on the short site leaves at
most $m-5$ chosen names and every other deletion at most
$m-6$, as required there.

We may also allow shortfalls on sites containing $T$ in the
first three cases if **every singleton deletion still leaves
at most $m-6$ chosen ordinary names**. This is the
[same use of the top sites](seven-centers.md#recovering-the-singleton-bounds)
as for two erased Hilton–Milner classes. The sign and boundary
arguments with one through three marks are unaffected. In the
cycle argument count the top sites as missing the designated
list. A disjoint site is ordinary and meets the list if stable.

## Checking the exceptions

Let $F$ have the two exceptions at $y$. With five marks put
$T$ equal to the four remaining marks. Each exception has
an ordinary point. We can erase the unit and $F$ and repair
**either one** of the two exceptions $E$. If tight, take a name
from $E-u+y$ outside its palette, with $u$ ordinary. Such a name
exists since demand increases by one. Give it $E$ and drop
from it sites through $y$ missing $E$, all outside $F$, as in
[ordered repair](repair.md#ordered-repair). If the other
exception meets $T$, this contradicts the preceding four-mark
bound. Thus both are ordinary.

For six marks write $B=T+a+y$ for the support,
$E_i=B-i$, $H$ for the Hilton–Milner class at $a$ and
$L=P(E_a)=P(E_y)$ for the common palette, using
[one-exception repair](repair.md#one-exception). Its size is
the total weight $W$. For each $i\in B$, $P(E_i)\subseteq L$.

Suppose first $F\in L$. One exception is $E_y$. The other $G$
meets both $E_a,E_y$ and misses $y$, so it meets $T$. It
cannot contain $T$ by the restriction on four common points.
Erase $H,F$ and the two units. The only possible losses are at
$E_a,E_y,G$. To recover the ordinary deletion bounds, use the
original sites on the $N=n-6$ ordinary points $V$ and the
columns $X+a,X+y$ over their four-sets. These use only the
$N-3$ names outside $L$, with at least two choices in both
columns. Deletion of any $v\in V$ loses at least one name
there, by comparison with $T+v$ which needs $W-1$ names and
uses neither $H$ nor $F$. Thus
[the two-column lemma](two-hm.md#two-columns-with-a-name-lost-at-each-point)
gives one name unused on the five-sets of $V$. Avoid it in
the columns too. Choose freely on ordinary sites using both
$a,y$. This leaves at most $N-4=m-6$ chosen names after
every singleton deletion, by construction at $a,y$ and by
$T+v$ elsewhere. The four-mark bound with the one lost site
$G$ now gives a contradiction.

Therefore $F\notin L$. It has a purely ordinary exception $E$.
Otherwise each exception meets $E_i$ for all but at most one
of the five $i\in B-y$. For some such $i$ the site $E_i$ then
meets both and contains $y$, so it belongs to $F$ by maximality.
This would put $F$ in $L$.

Erase $H,F$ and the units at $a,y$. Repair $E$ as before
using $E-u+y$. All names there avoid $L$ by disjointness
from $E_y$. In particular no drop occurs at $E_a$, whose
shortfall from erasing $H$ is covered by erasing the unit
at $y$ since $F$ missed $E_a$. If the other exception meets
$T$ apply the four-mark bound. If its only mark is $a$, the
unit erasure at $a$ already covers it because $H$ missed it.
Thus both exceptions again are ordinary.

## Erasing two units

Suppose two different units $y,z$ as above have such classes.
Erase their classes and their units, also erasing $H$ and the
unit at $a$ in the six-mark case. There is no deficit at
$E_a$ in the latter case since neither class belongs to $L$.
All possible losses are at the at most four originally ordinary
exceptions. If there are four distinct losses, repair one at
$y$ as above. The recipient at $E-u+y$ cannot be the class
at $z$, whose exceptions are ordinary, and in the six-mark
case it avoids $L$. The new drops through $y$ are outside its
erased class, so the mark pays for them.

This gives a saving with three remaining marks and at most
three ordinary five-sets omitted. There are $n-3\ge14$
ordinary points, contradicting the
[separate-symbol bound](ordinary-holes.md#a-separate-symbol-for-a-missing-site).
