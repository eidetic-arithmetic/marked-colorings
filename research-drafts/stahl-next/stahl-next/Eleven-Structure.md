# The only possible improvement at eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The three-class inequality](Eleven-Sharp.md#a-three-class-inequality) completes this reduction.

## Reduction

On five-sets of eleven points require $1+e(S)$ names and allow
$W+2$ intersecting families, where $e$ is any nonnegative integer
weighting, $W$ its sum and $e(S)$ its sum on $S$. Count each
missing membership separately. The [two-color construction](Opposite-Shifts.md#theorem)
and the $W$ prescribed stars give **100 losses**.

Any solution with at most 99 losses, after enlarging each family
to a maximal intersecting family, has **exactly three** classes
of diversity at least eight. Replace all other classes by full
stars at their most frequent points and cancel their payments.
What remains is one marked point $v$ with unit weight, and three
intersecting families with the constraints below. In particular,
arbitrary weights no longer enter the remaining problem.

Write $g(F)=|F|-\Delta(F)$ for diversity and $L(F)=210-|F|$ for
the charge. For the three families put $L_1\le L_2\le L_3$,
$C=L_1+L_2+L_3$ and $R_0=\lfloor 2(57-C)/3\rfloor$. Let $U(L)$
be the [maximum union at combined charge at most $L$](Opposite-Shifts.md#finite-check).
Then
$$
 \begin{split}
  14\le L_1\le 19,\qquad L_2&\le21,\qquad C\le57,\\
  g_i&\ge 363-R_0-U(C-L_i),\\
  \sum_{S}\left(1+[v\in S]-\sum_{i=1}^3 [S\in F_i]\right)_+
     &\le99+R_0.
 \end{split}                                                   \tag{1}
$$

## Replacing the small classes

The demand totals $462+210W$. The sum of the charges plus
the total overpayment, counting memberships in excess of
demand, is the total loss minus 42. Thus their sum is at most
57. By [the diversity and shadow bounds](losses-eleven.md#replacing-small-diversities),
$g\ge8$ costs at least 14. For $g=0,\ldots,7$ the shadow lower
bounds on charge are respectively
$$
                       0,4,7,9,10,10,9,12 .
$$
In particular $3g\le2L$ for these small diversities.

If we replace any selection by full stars at maximum-degree
points the loss rises by at most the sum $R$ of their
diversities. Suppose $j$ classes remain and $99+R<126$.
Write $a_i$ for the number of stars used at $i$ minus $e_i$,
so $\sum a_i=2-j$. On the complement of each point $x$ there
are 126 disjoint complementary pairs of sites. One pair has no
loss. As each remaining class serves at most one end,
$$
                   \sum_{i\ne x}a_i\ge2-j .
$$
Thus every $a_x\le0$. In particular at $j=2$ all $a_x=0$ and
the two remaining families have union at least $363-R$.

Suppose there are at most two classes of diversity at least
eight. Retain them and fill the two positions by classes of
largest remaining charge. Write $L$ for the retained charge.
If $L\ge20$, then $R\le\lfloor2(57-L)/3\rfloor\le24$ and the
[two-color tradeoff](Opposite-Shifts.md#theorem) contradicts
the required union.

For $L<20$ it suffices by the same tradeoff to show $R\le24$.
If one large-diversity class was retained then each removed
charge is at most five. Otherwise each is at most nine.
At charges at most eight we have $g\le2L(F)/7$ by the table.
If charge nine occurs among the removed classes, both retained
charges are at least nine, so the removed budget is at most 39.
At most four removed charges can be nine. Four give at most
24 exceptions and leave only three units of charge, too little
for another exception. With $t\le3$ such charges we have
$R\le6t+2(39-9t)/7\le24$. This deals with every case through
two large diversities.

With three large diversities we have $R\le R_0\le10$ for all
other classes. The $a_i$ sum to $-1$, so exactly one unit is
left. This proves the loss bound in (1). For the remaining
diversity bound, replace class $i$ as well. If $R_0+g_i\le26$,
then the other two cover at least $363-R_0-g_i$ sites, giving
the bound. If $R_0+g_i\ge27$ use $U(C-L_i)\ge336$ directly.
The inequalities on the charges follow by sorting and summing.

## Forced pairs at the two smallest charges

Only four large diversities could remain. Their charges are
14,14,14 and either 14 or 15. The other classes are full stars
since a positive diversity costs at least four. The argument
with complementary pairs leaves two weight units. There is
room for at most one overpayment, and none if a charge is 15.

Call a pair forced for a class if **every** five-set through
it is in the class. Each of the four classes has one of the
following collections of forced pairs.

* All three pairs of a triangle.
* The pairs from one center to three distinct leaves. For
  charge 15 only, two leaves are allowed instead.

Indeed for $f=210-L$ and $g\ge42-2(f-189)$ use the
[triangle table](losses-eleven.md#a-class-close-to-a-triangle).
There are no outliers and maximality fills the triangle.
Below this threshold the shadow bound
$K(g,5,4)\le L+g$ leaves $8,11,21$ at charge 14 and
$8,9,10,11,20,21$ at charge 15. At a maximum-degree center
the exceptions have three common points by the
[two-point test](thirteen.md#forcing-two-or-three-frequent-points)
on ten points, except possibly at $L=15,g=8$. There are at
least two common points then, by the
[greedy prefix check](thirteen.md#small-exception-lists)
with no outliers. Every site containing the center and any
common point intersects the whole class and hence belongs to
it. Run `leancap-run python3 -B losses_eleven.py` and
`leancap-run python3 -B eleven_structure.py`. The latter
[check](eleven_structure.py) visits 55,625 prefixes in the
exceptional case.

## Why four classes overpay

Use just the listed forced pairs. Call points outside the
remaining weight support ordinary. At most one class $J$ can
have an ordinary pair. Two such pairs fit in at least five
ordinary sites, each overpaid. We will produce at least two
overpaid sites when the charges are all 14 and at least one
otherwise.

**Two units at the same point $v$.** At least three classes
have only pairs through $v$. Each has at least two ordinary
leaves. If the fourth also has a pair through $v$, take $v$
and one leaf for each class. This gives four memberships
against demand three. There are multiple sites, since a leaf
choice can vary. Here and below, if a selection uses fewer
than five points it has multiple extensions. Otherwise
varying a selected point either gives a different site or
reduces the number of points.

Suppose the fourth has no pair through $v$. The other three
have at least eight leaf occurrences in ten ordinary points.
If two leaf sets meet, choose a shared leaf, a leaf of the
third class, $v$ and an ordinary pair of the fourth class.
If the three sets are disjoint their union misses at most two
ordinary points. The fourth class has at least three points
in its pairs, so choose a pair meeting that union. Use the
intersection point as one leaf and select the other two.
Both constructions give multiple sites by varying a free leaf.

**Two distinct marks $v,w$.** At most two classes have a
pair from $v$ to an ordinary point. Three such pairs fit
in multiple sites through $v$ avoiding $w$, which need only
two names. The same holds at $w$.

If there is a class $J$ with an ordinary pair, each other
class has a pair from a mark to an ordinary point. Two
use the same mark, say $v$. Use $v$, their two ordinary
neighbors and the ordinary pair of $J$. This gives an
overpayment off $w$. If all charges are 14 at least one
of the two neighbors can be varied. Otherwise both classes
would have to be triangles on both marks and one ordinary
point each, using both positions at each mark and leaving
none for the third class outside $J$.

If no class has an ordinary pair, each mark must be used
by exactly two classes with an ordinary neighbor. None
can use both marks this way. Thus all four are centered
at marks. If one includes the other mark among its leaves,
use both marks and one ordinary leaf for each of the other
three. Otherwise at least eleven leaf occurrences lie on nine
ordinary points. Use a common leaf for two classes and one
leaf for each remaining class, together with both marks.
These sites receive four names against demand three. When
all charges are 14 there are multiple choices in either
case. This completes the exclusion and the reduction.
