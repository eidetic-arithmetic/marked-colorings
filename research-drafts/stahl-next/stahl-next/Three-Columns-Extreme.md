# Three arbitrary weights at order 2k + 4

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For $k\ge4$ and $n=2k+4$ the price on the $k$-sets of demand
$1+e(S)$ with arbitrary nonnegative integer weights of total
$W$ supported on three points is $6+W$.

Use the [short window](Three-Columns-Near.md) on $2k+1$
ordinary points, so $p=3$. Suppose $5+W$ names suffice.
In the nonsmall flags choose the site on a given side
as a function of that side alone. Fix a total order of
ordinary names. On every small face with nonempty disjoint
lists choose the cone as follows.

* Prefer the sign whose list contains the **largest** name.
* Cone to the **smallest** name of that same list.

Make all other choices by the
[original rules](Three-Units-All-Ranks.md#relevant-faces).
These changes preserve reversal and use only one-sign
ordinary cones on the indicated faces. At the last step
there must be a nonzero chain on some pair of interlacing
$(k-3)$-sets $A,B$. Its two lists are disjoint sets of size
four by the [local count](Three-Columns-Near.md). Every term
uses all eight names.

## Keeping the largest name

Say the positive sign is preferred. Follow any contribution
through successive immediate enlargements. The lists remain
disjoint, and nonempty on small faces since at most $k-1$
points are deleted. Each small face reached uses a cone,
so tracing the term removes just the chosen name. While
the positive list still has at least two names and is
preferred, its largest name has yet to be used. This name
must therefore survive the next enlargement, as long as that
enlargement is small.

Consequently the first two additions must both be negative.
Indeed a positive addition would keep the positive list
unchanged and repeat the cone name. At each negative
addition only the name of the cone could be lost, since
all the other positive names still required must survive.
So the largest name remains, and the first three cones are
positive. A positive third addition would again repeat the
cone, so the negative side now reaches size $k$.

The remaining five names must come from a nonsmall flag.
Every horizontal step on that flag must add a negative point.
A first positive addition would leave the positive side too
small for a site and would repeat the negative name, by
the choice of sites. But five distinct negative names are
impossible on the original four-name list. This contradiction
proves the lower bound. The usual coloring and stars give
the upper bound.
