# At most one double

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

A [minimum-mass first failure](heavy.md#theorem) at rank five
has either five through ten units, or one double and four
through seven units. By [the preceding reduction](three-doubles.md#theorem)
it remains to exclude two doubles and four units at orders
16 through 28.

## An additional unit beside two assignments

Suppose a unit $x$ centers a Hilton–Milner class and another
unit $y$ centers a maximal class with four common points in
its exceptions. Write $B$ for the six positive points.
The first exception is $B-x$ and the second trace is exactly
$B-\{x,y\}$ by [moving the center](moving-hm.md#theorem).

At $n\ge20$ no third unit $v$ can center a distinct class with
at most three exceptions. Indeed erase these three classes
and units, keeping the three marks $T=B-\{x,y,v\}$. Each
erased membership through its own center is paid. The first
exception is $T+v+y$ and the second list consists of extensions
of $T+v$ missing $y$. They cost at most one on each pair
through $v$, even together. The third list costs at most three
more sites, contradicting the [star theorem](top-star.md#theorem).
This works for arbitrary retained weights. At $n=19$ the
same argument applies to a third class with two exceptions
sharing fewer than four points, since
[both are ordinary](two-exception-units.md#result).

## Counting assignments

Choose a saving at these weights with a unit Hilton–Milner
center if possible, then maximize classes by inclusion.
Use [the mass-eight profile test](triple-units.md#repeated-centers-and-companions).
Its hypotheses on the first two assignment stages hold here.
Neither double can pay, by [repair](three-doubles.md#theorem).
The Hilton–Milner count $k$ is at most one, and at $k=1$
the four-set count $f$ is at most one, with no duplicate
Hilton–Milner class when $f=1$. At $k=0$ allow four units
at sixteen and at most two thereafter by
[three unit centers](arbitrary-six.md#theorem).
The repeated-center comparison for $k=0,f=2$ needs only
that these assignments are at units. The test leaves
$k=1$ and $n\ge20-f$.

Use [the third assignment stage](no-triple.md#four-more-assignments-suffice)
with limit **$5-f$**. The doubles pay at most four. For
$f=0$ at most one more unit can pay by
[two short lists](two-short-lists.md#applying-the-result-to-unit-centers).
For $f=1$ no further unit can pay by the preceding argument.
At nineteen two exceptions sharing four points would already
have been assigned at the second stage at an unused unit,
by [the exact size](triple-units.md#repeated-centers-and-companions).
Thus the same sorted and cheapest deletion tests apply.

## Replay

Run `leancap-run python3 -B one_double.py`. The
[checker](one_double.py) enumerates all splits with the two
extra charge bounds. For $f=0$ the sorted twelve-point test
excludes 539 and deletions to ten, eleven and twelve exclude
95, 211 and 3. For $f=1$ the sorted eleven- and twelve-point
tests exclude 259 and 425, and the deletions exclude 151,
214 and 36. No split remains.
