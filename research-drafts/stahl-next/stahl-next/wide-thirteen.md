# A common pair down to 378 members

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $F$ be any intersecting family of at least 378 five-sets on
thirteen points. Put $L=495-|F|$. At a point $x$ of maximum
degree write $g$ for the number of members missing $x$, called
exceptions. **No maximality assumption is needed.**

* For $0\le g\le10$ a pair occurs in all but at most two exceptions.
  If $L\le111$ one can use a triple with the same allowance.
* For $11\le g\le37$ a pair occurs in **every** exception.
* Otherwise $92\le g\le121$ and a triple containing $x$ meets
  all but at most one member of $F$ at least twice. At **any**
  of its three points one can thus take the opposite pair with
  at most one exception outside that pair.

In the first two cases use the following stronger choices at lower
charges. The short lists can also use the traces above.

| Charge | Either at most this many exceptions | Or |
|---:|---:|---|
| $\le96$ | 3 | Triple missing at most one |
| $\le99$ | 4 | Triple missing at most one |
| $\le105$ | 5 | Triple missing at most one |

Run `python3 -B wide_thirteen.py`. This sharpens the
[earlier table](thirteen.md#a-table-for-the-next-classes), in
particular for families produced by restriction. A common pair
can be hidden by prescribing just one edge of a matching.

## Locating the gap in diversity

Use the [degree variance argument](thirteen.md#excluding-high-diversity)
with the same Kruskal–Katona notation $K(a,k,i)$ for the smallest
$i$-shadow of $a$ distinct $k$-sets. Write $f=|F|$.
We still have $K(g,7,4)\le L+g$. For $g\ge122$ and $L\le117$
the maximum degree is at most $495-K(g,7,4)\le202$.
Removing any point leaves at most 288 members by the twelve-point
diversity bound there. Hence the same estimates would require
$$
 \frac{330}{25}(66f^2/1287-10f)
      \le 13(202-5f/13)(5f/13-f+288),
$$
which fails for every integer $378\le f\le495$.

For $17\le g\le121$ the shadow inequality gives exactly the
ranges $17$ through $37$ and $92$ through $121$. Apply
[the two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
with limit 117. In the lower range two points have degree $g$
in the exceptions, in the upper range two points $y,z$ have
degree at least $g-1$. With limit 105 the lower range gives
three points of degree $g$.

## Freedom to choose a triangle center

In the upper range at least $g-2\ge90$ members contain $y,z$
and miss $x$. There are $\binom{10}3=120$ possible members of
this kind. Three members meeting $xyz$ only at $x$ would rule
out at least $K(3,6,3)=34$ of them. Thus there are at most two
such members. With the at most two exceptions missing $y$ or $z$,
at most four members lie outside the family of 405 sets meeting
$xyz$ at least twice.

A member outside that family meeting the triple only at one
point rules out 20 members through the opposite pair and missing
that point. A member avoiding the triple rules out at least as
many for each of the three pairs. If two different pairs are
affected then $f\le405-40+4<378$. Thus all the outside members
use the same single point of the triple. At most two can use
$x$ and at most one can use either of the other points, by the
degree bounds. Even two would give
$f\le405-K(2,6,3)+2=377$. This proves the last alternative.

## At most sixteen exceptions

For at most three exceptions use a pair or triple inside one
exception if needed. For four through sixteen, run the
[greedy prefix test](thirteen.md#small-exception-lists)
with the following parameters. It only needs the forbidden
four-sets of the exceptions and their mutual intersection.

| $L$ at most | $g$ | Trace size | Misses | Prefixes |
|---:|---:|---:|---:|---:|
| 117 | 4–10 | 2 | 2 | 29482 |
| 117 | 11–16 | 2 | 0 | 92093 |
| 96 | 4 | 3 | 1 | 86 |
| 99 | 5 | 3 | 1 | 159 |
| 105 | 6–16 | 3 | 1 | 19588 |
| 111 | 4–10 | 3 | 2 | 24321 |
