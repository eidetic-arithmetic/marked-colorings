# The original link above a ground of least surplus

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) at rank
five every residual weight is **at most four**. Thus to settle
the last residue at all orders it suffices to prove
$$
                 \chi_{21}(KG(n,5))=5n-8\qquad(16\le n\le31).
$$
These are joint tests, using the [exclusion at order 32](thirtytwo.md#result). Complete the residual weights to four
by adding stars.

Suppose $x$ has weight five and let $q$ be the mass off $x$.
The [link test](link.md#theorem), [weight-five prices](laminar.md#repair-and-the-preliminary-list),
[grouped stars](star-prices.md#result), [four marks](four-marks.md#theorem)
and [fifteen-point theorem](unpaid-fifteen.md#theorem) leave
$16\le n\le22$ and $4\le q\le6$.

Use the [original link profiles](link.md#budgets-before-restriction)
with the weight-five test `at_five`. A maximal nonstar
class above triangle size $K$ is large and is assigned to a
maximum-degree center. Its exceptions are its members missing
that center. The counts are

* $j$ small classes,
* $p$ large classes centered at $x$, each with at most three
  common points in its exceptions by [repair](laminar.md#repair-and-the-preliminary-list),
* $u$ Hilton–Milner classes, and $r$ other large classes
  centered off $x$.

Their sum is $n-4+q$. Write $T_i$ for the
[size bounds](five.md#normalization-and-capacities). The $p$
classes each have size at most $T_3$. Let $E$ be the upper
bound on the total number of exceptions from the profiles.
All tests use the same maximal classes.

## Two types of cheap deletion

When $q=5$, **$u\le n-12$**. With five positive weights all
Hilton–Milner centers are ordinary. With six positive weights
the other five are units, and [at most one of these points](two-hm.md#theorem)
can be a Hilton–Milner center. Thus $n-11$ such classes would
allow removal of $n-12$ centers and their classes, possibly
after using one class to pay for the single marked center's unit.
More explicitly, if any such center is marked remove its unit
and one of its classes first. This leaves at least $n-12$
classes with centers now ordinary. Remove exactly $n-12$ of
them, deleting their centers and padding with ordinary points
to make $n-12$ distinct points. We reach a saving at twelve
with at most $n-11\le11$ losses, impossible by
[the matching theorem](ten-losses.md#theorem).

When $q=4$ there are four units off $x$. All Hilton–Milner
centers are ordinary, as are all centers of large classes with
four common points in their exceptions, by
[the four-leaf exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
In particular $u\le n-13$. If $n-12-u\le3$, at most
$n-13-u$ of the $r$ classes have four common points. Otherwise
remove all $u$ and enough of those classes to make $n-12$,
deleting their ordinary centers and padding as before. On
twelve points prescribe a matching hitting each of up to three
four-sets. If two share a pair use it and an edge in the remaining
set avoiding its endpoints. Otherwise Hall's condition for two
representatives per set follows from the pairwise intersections
of size at most one. Complete the matching arbitrarily. The
retained sites have at most $u\le9$ losses, again impossible.

## Local exception budgets

On any $m=10,11,12$ points a large class with $g$ exceptions
retains at most $\min(g,m-3)$ of them. Indeed with five or
more, all but at most one contain a fixed four-set by the
[tail calculation](projection.md#longer-lists). With four
common points use $\min(g,m-4)$.

Use [the size table](link.md#keeping-the-number-of-exceptions-in-the-price-table)
for each large class and maximize the sum of these allowances,
including one per Hilton–Milner class, subject to the two
deletion tests and
$$
       \sum_{p+r\text{ classes}} |F|
              \ge \binom n5+(5+q)\binom{n-1}4-jK-uT_5.
$$
In `exceptions` we use the upper bounds on sizes. Take
$m=10$ for $j\le1$, $11$ for $j=2$ and $12$ otherwise.

For $j\le3$ the bounds required on these grounds are respectively
126, 70 and 42. To see this, replace the large classes by full
stars. Sort the center counts minus the weights, of sum $n-9-j$.
Fewer losses would leave an intact complementary pair on the
first ten points, so their sum is at least $2-j$. If the
eleventh entry were positive, adding the tail would already
exceed $n-9-j$. Thus at least eleven entries are nonpositive,
excluding $j\le1$. For $j=2,3$ take the first $m$ points, or all
the nonpositive entries if fewer. On eleven points this leaves
at least $j-2$ units of demand beyond the base, by subtracting
the positive tail if $j=3$. Use the [seventy-loss bound](large-thirteen.md#at-least-five-classes-of-size-at-most-405).
On twelve points $j=3$ and even unmarked demand costs
[at least 42 losses](ten-losses.md#theorem).

## Pricing the original link after sorting

Here is the general calculation at a point $x$ of weight $h$.
Put $A=\binom{n-1}4$, $B=\binom{n-2}3$, and let $X$ bound
the size of any large class at $x$. Keep the original link
price
$$
                  L=(1+h)A+qB-pX-(r+u)B .
$$
Only off-center exceptions can further reduce what the small
classes must pay there.

On the $n-1$ points **off $x$**, sort the center counts minus
the weights. Their sum is $r+u-q$. Use the first
$$
                  m=n-1-r-u+q=j+p+8-h
$$
points whenever $10\le m\le n-1$. Their sum is nonpositive.
This is immediate if the last chosen entry is nonpositive.
Otherwise each of the remaining $r+u-q$ entries is at least one.
Thus even paying all large classes centered off $x$ as stars,
the five-sets on these $m$ points require at least $\binom m5$
further payments in total before counting exceptions. This gains
$q$ points over avoiding all other centers. The claim is about
**total** demand on this ground, so no recursive deletion is
used on it.

Apply the [link price inequality](link.md#the-price-of-an-original-link)
with this $m$, $L$, residual demand $\binom m5-E$ and the full
Erdős–Ko–Rado cap $\binom{m-1}4$. The link and the smaller
ground are disjoint collections of sites. Charging all $E$ on
the latter is valid since every supporting line charges a
residual payment at least as much as a link payment.

## Replay

Run `leancap-run python3 -B sorted_link.py`. The entries count
profiles eliminated at their first successful comparison.
For $h=5$ the routine `profiles` uses the maximum allowed
large size at $x$ in place of $X$. The input mass range is
also checked in [the full calculation](five.py).

| Mass off $x$ | Hilton–Milner centers | Capacity after four-leaf bound | Local losses | Sorted link |
|---:|---:|---:|---:|---:|
| 4 | 0 | 152 | 66 | 13 |
| 5 | 432 | 0 | 28 | 3 |
| 6 | 0 | 0 | 29 | 10 |
