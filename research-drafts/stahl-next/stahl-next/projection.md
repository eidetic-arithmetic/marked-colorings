# When can a restriction exceed triangle size?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $12\le m<n\le36$. Write
$$
 A_m=\binom{m-1}4,\qquad B_m=\binom{m-4}4-\binom{m-4}2,\qquad
 K_m=A_m-B_m .
$$
Thus $K_m$ counts five-sets meeting a fixed triple at least twice.
Take a **maximal intersecting** family $F$ of five-sets on $n$
points with $|F|\le K_n$. Restrict to any $m$ points, obtaining
$F'$. Write $L=A_m-|F'|$. Choose a maximum-degree point $x$ on
the restriction and let $g$ count its exceptions there.

**If $|F'|>K_m$ then for $m\ge13$ every member of $F$ missing
$x$ survives the restriction and $g\in\{2,3\}$.** For $m\ge16$
only two exceptions are possible. For $m\ge22$ the restriction
never exceeds triangle size. For $m=12$ the survival assertion
holds except possibly at $g=8,L=41$.

Here are all the allowances when $L<B_m$. Each row bounds $L$
from below, using the last applicable column in order of increasing
original size $n$. A dash makes no change.

| $m$ | $g$ | $n=m+1$ | $n\ge14$ | $n\ge15$ | $n\ge16$ |
|---:|---:|---:|---:|---:|---:|
| 12 | 3 | 40 | 37 | — | 36 |
| 12 | 4 or 8 | 41 | — | — | — |
| 13 | 3 | 86 | — | 85 | 82 |
| 14 | 3 | 163 | — | — | 157 |
| 15 | 3 | 270 | — | — | — |

For $g=2$ require $n\ge18$ and $m\le21$. Use
$$
      L\ge 2\binom{m-6}4-\binom{m-11+t}4-2,
      \qquad t=\begin{cases}1&n<22,\\2&n\ge22.\end{cases}
$$
In particular a class of size at most 726 at fifteen retains at
most **552 at fourteen, 410 at thirteen and 293 at twelve**.
Use `small_charge(n, m)` in [the checker](projection.py) for the
unconditional lower charge, including $B_m$. Run
`python3 -B projection.py`.

## An exception using a deleted point

Assume $L<B_m$. Then $g\le m-4$ by the
[diversity and shadow tests](heavy.md#two-four-sets-suffice-above-triangle-size)
on this ground. The checker includes the same Kruskal–Katona
comparison at twelve through fourteen. On the $m-1$ points
different from $x$, at most $B_m+g-1$ four-sets are forbidden
at $x$ by disjointness from an original exception.

An exception using a deleted point must project to a four-set
$R$, since three or fewer points would forbid $\binom{m-4}4$
or more. All such projections agree since two different ones
forbid at least
$$
             2\binom{m-5}4-\binom{m-6}4\ge B_m+m-4 .
$$
If they exist, $R$ already forbids $\binom{m-5}4$ four-sets.
A retained exception $E$ missing a point $a\in R$ adds
$\binom{m-7}3$ through $a$. This leaves room for at most
$$
 B_m+m-5-\binom{m-5}4-\binom{m-7}3
                       =\binom{m-8}2-2
$$
more. Missing a second point of $R$ adds at least
$\binom{m-8}3$ beyond these. This is impossible unless $m=12$
and equality holds throughout, giving $g=8,L=41$.

Otherwise $E$ misses just $a$. A second retained exception
missing just $a$ adds at least $\binom{m-8}2$ new four-sets,
by using $a$ and a point of $E$ outside the second exception.
One missing a different point of $R$ adds the full
$\binom{m-7}3$ since $E$ contains that point. Hence all original
exceptions contain $R$ apart from at most one meeting it in
three points.

**This last pattern already makes $F$ large.** On the original
ground it forbids at most
$\binom{n-5}4+\binom{n-7}3\le B_n$ four-sets. Every other
extension through $x$ belongs to $F$ by maximality. Adding any
one exception gives size above $K_n$. With no exceptions $F$
is a star, also impossible. This proves the survival assertion.

## Counting when all exceptions survive

Let $D_i$ count $i$-sets off $x$ on the retained ground disjoint
from some exception. The two charges are now exact by maximality.
$$
 L=D_4-g,\qquad A_n-|F|=L+\sum_{i=0}^3\binom{n-m}{4-i}D_i .
$$
Use the [greedy prefix test](thirteen.md#small-exception-lists)
through $g=m-4$ for $m=12,13,14$ and through $g=3$ for $m=15$.
For maximum target length $s$, keep prefixes with $D_4<B_m+s$
and test the two charges at every
prefix. All candidate pools decrease by the same rule of maximum
marginal gain. The counts are 444, 245, 250 and 16. For each
larger original size require the second charge to reach $B_n$
before checking the table.

For $m\ge16$ one exception would make $F$ large. With two
meeting in $t$ points the displayed two-exception expression is
exact at both orders with the actual $t$. The checker compares
all four possibilities. With three exceptions use the
[common triple and two-point cover](heavy.md#two-four-sets-suffice-above-triangle-size).
Two of the three tail edges share a point, so all but one
exception contain a quadruple and the last meets it in three
points. This was excluded above.

## Longer lists

For $m\ge15$ and $g\ge4$ the same common triple and two-point
cover apply. A common quadruple, including one with a single
outlier, has already been excluded. Use the
[tail graph count](link.md#keeping-the-number-of-exceptions-in-the-price-table).
Both ends of a covering pair have at least two neighbors outside
the pair. Denote their counts by $a,b$, the size of the union
of the two neighbor sets by $v$ and the indicator of the edge
between the two ends by $e$.

For a tail ground of size $d$ the excess over triangle size is
$$
 \binom{d-2}2+\binom{d-2-a}{3-a}+\binom{d-2-b}{3-b}
 +(1-e)\binom{d-2-v}{4-v}+a+b+e-\binom d2 .
$$
Use zero for an out-of-range binomial. For $d=m-4$, positivity
forces $a=b=2$, $e=0$ and $v=2$ or 3. The expression stays
positive at $d=n-4$, impossible for $F$.

This calculation also gives a fact about **arbitrary** families
above triangle size at orders fifteen through thirty-six. Five or
more exceptions at a maximum-degree point have a common quadruple
apart from at most one, which meets it at least three times.
Indeed the excess formula is an upper bound without maximality.
Together with [the fourteen-point version](fourteen-centers.md#four-large-classes-on-one-matching)
this makes every such list [admissible](six-centers.md#a-matching-lemma)
on any twelve points.
