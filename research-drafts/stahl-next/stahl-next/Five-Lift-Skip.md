# Three more small classes besides the three rows

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure on sixteen points call a class
large if it has more than 936 members, and small otherwise.
Fix a deficient four-set $X$ without five-extension options,
all three four-extension options small. Use the
[eleven-point notation](Five-Lift-Eleven.md#theorem), including
the four ordinary names and $Q=P-d$. At a maximum-degree point
of a large class we have the following rules.

* A center in $X$ requires the class to be absent on $Y$.
* A center outside $X$ in a class present on $Y$ requires that very
  singleton core on $Y$, with one possible exception. At most
  one ordinary name can be large, and its center must be $d$.
* A class absent on $Y$ with center outside $X$ determines $X$
  uniquely. Here and below choose one fixed maximum-degree point
  per large class.

Thus there are **at least six small classes**, three on the rows
and at least three ordinary. By [the joint computation](Exterior-Spectrum.md#the-joint-computation)
such an $X$ must exist, so at least **25 distinct** such $X$
are required. At least **19** of them have every large
center of an absent class in $X$, since there are at most six large
classes.

More generally none of the four ordinary families can lie in
a triangle with at most one outlier. If it has a center $u$
other than $d$ with at most eight exceptions, this too is
impossible.

## Short lists missed by a matching

For a point $y$ in $P$ take $P-y$ and all its perfect matchings
with a pair in each row. A site is retained if it takes one point
per pair. For any of the following lists of five-sets on $P-y$
at least one such matching retains none of the list.

1. Sites containing a fixed $r$-set, together with up to $2r-3$
   other sites, for $2\le r\le5$.
2. Sites containing either of two prescribed four-sets, together
   with up to two other sites.

Here is a finite proof. Run the [enumeration](Five-Lift-Skip.cpp).

~~~bash
g++ -std=c++17 -O3 -march=native Five-Lift-Skip.cpp -o /tmp/Five-Lift-Skip
leancap-run /tmp/Five-Lift-Skip
~~~

Use bits $0,\ldots,10$ for $P$ with $d=10$, and rows
$012d,345d,6789$. Take $y=0,6,10$ by symmetry. Generate matchings
by pairing the first free point with each other free point.
A set occurs in a retained site exactly when it contains no pair.
The checker stores its set of matchings as a bit mask. For the
first prescribed set take one representative per size of
intersection with each row, recording $d$ separately and allowing
an exchange of the first two rows with the flag for $y$.
The remaining points private to each row, other than $y$, can
be permuted freely. Take all possibilities for the second prescribed
set when present.

Remove the matchings hit by the prescribed sets. To cover those
left by individual sites, choose a site hitting the first uncovered
matching and recurse, starting with the indicated allowance.
Stop when the maximum number of hits per site times the remaining
allowance is insufficient. This never gives a cover.

| Omitted point | Matchings | Maximum hits | Calls |
|---:|---:|---:|---:|
| 0 | 171 | 32 | 400,705,804 |
| 6 | 189 | 32 | 83,459,549 |
| 10 | 135 | 24 | 111,110,138 |

## Locating the large centers

An ordinary family on restriction to $P$ has at least 64 members.
Indeed the [eleven-point bound](Lower-Cores.md#theorem) gives 85
for it together with the three row restrictions, each of size
at most seven and nonempty since on $Y$ it has core size four.
Thus no center in $X$ or at $v$ can have at most eight exceptions
in an ordinary family. For a center $u\in Q$ use the matching
at $y=u$ with $r=5$, contradicting the
[projection theorem](Five-Lift-Eleven.md#theorem).
This also excludes a triangle with at most one outlier. If the
triangle has a vertex in $Q$, take
$r=2$ with the opposite pair, ignoring a prescription if either
endpoint was deleted.
Otherwise the triangle uses at most one point of $P$, giving at
most one member there.

A [large class](Lower-Five.md#testing-a-fourth-center) has at most
nine exceptions on any twelve points off its center. More than
four such exceptions have a common four-set with at most one
outlier. The bound of 64 rules out any large ordinary center
outside $P$. The matching argument with $r=5,4$ excludes a large
ordinary family centered in $Q$. At $y=d$, if two ordinary families
were large with this center, the union of their lists on $P-d$
would be covered by one of the two tests above. Two lists of
size at most four cost eight sites, a four-set and one outlier
beside four sites cost a four-set and five sites, and two
four-sets leave at most two outliers. A matching avoiding this
union would see at most two ordinary names, again impossible.

It remains to check the other center assignments. A large class
centered in $X$ has at most nine members on $Y$. If nonempty,
it and the three small row classes would retain at most nine sites
on a matching of $Y$ taking an internal pair private to each row.
This contradicts [ten losses](Lower-Cores.md#theorem). Finally
suppose a large class has singleton core $u$ on $Y$ but a
different maximum-degree point $x\in Y$. Its members using both
points number at most $\binom{14}3=364$. A member through $x$
missing $u$ consists of four points of $P$ and one of $X$ by the
[singleton theorem](Five-Lift-Witness.md#theorem), giving at
most $4\binom{10}3=480$ possibilities. With at most
[twelve exceptions](heavy.md#two-four-sets-suffice-above-triangle-size)
off $x$, this does not reach 937.


For the last rule, every extension of $X$ is in the absent class
by maximality. Eleven of these miss its center outside $X$.
The class has at most twelve exceptions, and two distinct four-sets
share at most one extension. This proves uniqueness.
