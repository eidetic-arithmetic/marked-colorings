# The five prescribed four-sets on sixteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Give sixteen points four units of nonnegative integral weight,
with at most one double point and no higher weights. Write
$w(S)$ for the sum on a site $S$. Let $R_1,\ldots,R_5$ be
four-sets, allowing repetitions. Suppose each point $x$ is in
at least $1+w_x$ of them. On the five-sets require disjoint
palettes at disjoint sites and at least
$$
                 1+w(S)-\#\{i:R_i\subseteq S\}
$$
names at $S$. Then **at least eleven names are necessary**.

Thus the last profile with $t=a+1$ in the
[opposite restriction](Eighteen.md#the-remaining-fifteen-profiles)
is impossible. There would be just ten unprescribed names.

## Choosing the three marks

The sum of the row sizes is twenty, so every point has exactly
the required degree. Pay one row at a positive point it contains,
dropping the row and lowering the weight there by one. This cannot
increase demand at any site. Designate three points containing
all remaining weight as marks, allowing a mark of weight zero.
The other thirteen points are ordinary. The four remaining rows
have disjoint ordinary parts, since an originally positive point
made ordinary has lost an incidence.

We can make the choice so that one of the following holds.

* All ordinary parts have size at least two, and there are
  at most six incidences in total with the three marks.
* There is one singleton ordinary part, and the other twelve
  ordinary points are partitioned by three ordinary rows.

With four unit points there are eight marked incidences before
payment, so at most two rows contain three or more unit points.
If there are two rows consisting of all four points, pay either
at any of them. This gives the second alternative. Otherwise pay
a row containing the most unit points. If another row contains
three unit points, make the payment at one shared with that
row. The three remaining unit marks have degree at most two
each, and no surviving row contains all three.

With a double point and two single points, pay at the double,
using a row containing all three positive points if present.
This works unless two such rows occur. Then both singles occur
just there, and the double belongs to one further row. Pay a
single point in one of the two rows and choose a zero-weight
mark in an originally ordinary row. The two remaining positive
points have weights two and one, with remaining degrees two
and one. The third mark has degree one. Again no row contains
all three marks.

## The price after payment

Apply [the three-mark theorem](Upper-25-Three-Marks.md#theorem)
with $m=13$, $p=5$, $W=3$. We check all its conditions.

Every ordinary six-set contains at most one whole row and hence
has an allowed site. In the first alternative, any ordinary
triple contains at most one full two-point projection. In the
second alternative choose a pair avoiding the singleton.
Thus each triple has a pair which together with the marks
contains no row.

In the first alternative, at most one pair of marks can occur
together in more than one row. Indeed no row has three marks,
so two such pairs would use eight incidences. For either of
at least two choices of $i$, the other two marks therefore have
at most one common row. Given an ordinary four-set $X$ with
each $X+j$ free of rows for the three marks $j$, choose a
triple inside $X$ omitting a point of this common row if its
ordinary part is present. With the marks other than $i$ it
cannot contain a row. A row using at most one mark would
already occur on some $X+j$. In the second alternative this
argument works for any $i$, since the only mixed row uses
all three marks.

Suppose ten names suffice. Choose one name on each ordinary
five-set containing no row. For an ordinary pair $E$, write
$h(E)$ for the number of rows contained in $E$ together with
the three marks. That site needs $4-h(E)$ names, so at most
$6+h(E)$ names occur on allowed ordinary sites avoiding $E$.

In the first alternative [the short projection bound](Upper-25-Palette-Thirteen.md#theorem)
now gives at most eight ordinary names, at most seven off any
point outside the rows, and at most seven off at least one
of any two points in the same nonempty list of rows. In the
second alternative [the singleton projection bound](Upper-25-Palette-Singleton.md#theorem)
gives exactly the needed conditions. Every point is in a row,
and the singleton is alone in its row membership.

The three-mark theorem therefore requires $16-8+3=11$ names,
a contradiction.
