# Seven marks force a four-extension choice

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure on $17\le n\le25$ points, with
maximal classes and mass seven, **some deficient four-set has no
five-extension choice**. Its best additional choice then has
[exactly four extensions](Upper-25-Deficient.md#theorem).

Suppose otherwise. As in [the conflict count](Upper-25-Mass.md#pricing-the-original-conflicts-on-a-smaller-ground),
write $d$ for the minimum deletions to make a class's transversal
four-sets and all its five-extension four-sets intersecting. We have
$\sum d\ge126$. Delete ordinary-centered Hilton–Milner classes and
their centers, [padding the deletions](Upper-25-Mass.md#removing-ordinary-centers)
to retain $13\le m\le25$ points, $m-2$ classes and at most $25-m$
lost payments. Keep **original** values of $d$ and original
transversal pairs. Among the remaining classes let

* $h$ count marked Hilton–Milner classes, all with $d=0$,
* $a$ count classes with four transversal pairs, of which $c$ have
  $d=1$ and the others $d=0$,
* $j=m-2-h-a$ count the rest.

The four pairs share a center and their other endpoints form a
four-set $Q$ contained in every exception at that center. The
[deletion limit](Lower-Nine.md#permutation-bound) gives $d\le1$.
By [the split count](Upper-25-Balance.md#theorem) and
[the copy bounds](marked-copies.md#result) we have $1\le h\le3$,
with a [triple at one center](Upper-25-Mass.md#theorem) excluded.

## Sharper size bounds

On any $l\ge12$ retained points use $T_5(l)$ and $T_4(l)$ for
the first two groups, except that when $d=1$ use
$$
         P_l=\binom{l-1}4-\binom{l-5}4+5.
$$
Indeed at most five original members contain none of the four
transversal pairs by [the two-part estimate](Upper-25-Tradeoff.md#theorem).
The number containing such a pair cannot exceed the first two
terms even when some leaves or the center disappear.

For the other $j$ classes use the minimum of $T_3(l)$,
[the split bound](Upper-25-Balance.md#two-uses-of-the-split) and
[the global bound (1)](Upper-25-Tradeoff.md#theorem) at order $l$.
The latter applies on every restriction. Remove whichever of the
$r$ original witnesses are present. The remaining products are
still annihilated by all $r$ independent four-products in dimension
nine. Only the final colex estimate uses the smaller ground.

For $d\ge16$ at most one original transversal pair can survive.
Keep the previous bound with one pair. For no surviving pair refine
the [spectral test](Exterior-Spectrum.md#recursive-size-bounds)
in the split bound throughout its recursion, starting at ten points.
For $f$ members on $l$ points and degree interval $[L,M]$, write
$R$ for the remainder of $5f-lL$ modulo $M-L$, or zero for a
singleton interval. Subtract
$$
                          R(M-L-R)
$$
from the upper bound $l(M-5f/l)(5f/l-L)$ on the sum of squared
degree deviations. Indeed at fixed sum the sum of squares is
maximized with at most one entry strictly inside the interval,
by transferring mass from a smaller interior entry to a larger
one. The sole interior entry if present is $L+R$. This sharp
interval bound is still monotone in the upper endpoint by inclusion.

Call the resulting capacity $C_l(d)$ and let $D_l(j,s)$ be the
maximum sum of these capacities at total cost $s$, by the
[usual recurrence](Upper-25-Mass.md#removing-ordinary-centers).
The replay checks monotonicity in $d$, so a lower bound on the
total cost suffices.

## Deleting centers

Run `leancap-run python3 -B upper25_seven.py` for the
[integer calculation](upper25_seven.py). We give the full tests.
Delete another $u$ ordinary-centered four-pair classes and their
centers with ordinary padding. This is possible even when some of
these centers were previously deleted. Optionally delete one marked
unit and drop $b$ Hilton–Milner and $q$ four-pair classes at this
unit. With $p=0,1$ indicating this last deletion put
$l=m-u-p\ge12$, $c'=\max(0,c-u-q)$. Each dropped four-pair class
costs at most $l-4$ exceptions. The following room must be nonnegative.
$$
\begin{aligned}
 &D_l(j,126-c)+(h-b)T_5(l)+c'P_l+(a-u-q-c')T_4(l)\\
 &\quad +25-m+b+(u+q)(l-4)-\binom l5-(7-p)\binom{l-1}4 .
\end{aligned}
$$
The undeleted classes among the $a$ contribute at least $c'$
of the cheaper capacities. At $u=p=0$ the room also bounds the
**total excess above demand** on all sites of the retained ground,
since total shortfall is at most $25-m$.

The first test $u=p=0$ forces $h\ge2$. With $u=0$, $p=1$ and
$b+q=3$ the room is negative, so a marked unit centers at most two
classes from the first two groups. A double mark centers none by
[ordered repair](repair.md#exceptions-through-a-common-trace):
no other mark can have its weight. Thus if $r$ of the $a$ classes
have marked centers, $r\le14-h$. Test every $0\le u\le a-r$
down to order twelve with $p=0$.

If $h=3$, two distinct marked centers share one six-point block
among seven units, by [the block rules](marked-copies.md#blocks-and-multiplicities).
At most two further marks center four-pair classes, both in the block,
by [moving centers](seven-centers.md#result). Thus $r\le5$.
The tests give $r\ge4$, so two four-pair classes repeat at one of
these further marks. Take $u=a-r$, $p=1$, $b=0$, $q=2$. Each
Hilton–Milner class loses a leaf, decreasing its capacity by
$\binom{l-6}3+1$ since the exception disappears and all members
must now use a retained leaf. The resulting room is negative.

For $h=2$ the remaining upper bounds are as follows.

| $m$ | $j$ | Minimum $r$ | Maximum initial room |
|---:|---:|---:|---:|
| 20 | 5 | 10 | 42 |
| 21 | 5 | 9 | 60 |
| 22 | 5 | 9 | 5 |
| 22 | 4 | 12 | 4 |
| 22 | 3 | 12 | 65 |

In all these rows the loss from $P_m$ or $T_4(m)$ down to $T_3(m)$
alone exceeds the room. Thus each four-pair class retains every
one of its original pairs by [the restriction theorem](retained-five.md#theorem).

## Excess on sites through two marks

The $r\ge9$ classes need at least five marked centers. With six
positive weights the [six-mark theorem](moving-hm.md#theorem)
allows at most one other unit center besides the Hilton–Milner
center. With seven units and two distinct Hilton–Milner centers the
[seven-mark theorem](seven-centers.md#result) allows at most four
centers altogether. Hence we have seven units and two identical
Hilton–Milner classes at a single point $x$, with block $B$ of size
six. They exhaust the allowance at $x$. Since only one mark is
outside $B$, some $y\in B-x$ centers two four-pair classes.

Consider either of these classes $F$ at $y$, with leaf set $Q$.
Write $E_i=B-i$. All six $E_i$ have the same palette by
[one-exception repair](repair.md#one-exception) at $x$.
If $Q$ meets $B$, the class serves some $E_i$ through $y$ by
maximality, so it serves $E_y$ too. Hence $Q=E_y-z$ for some
$z$. We claim $z\ne x$.

Indeed if $Q=B-\{x,y\}$, use one of the two Hilton–Milner classes
to take every exception of $F$ other than $E_y$, as in
[the center transfer](moving-hm.md#transferring-the-other-exceptions).
Each old member of that class missing $y$ meets $Q$, since it
contains $x$ and meets $E_x=Q+y$. Drop all members disjoint from
an addition. They contain $y$, meet $E_y$ and were outside $F$.
Replace $F$ by the full Hilton–Milner class at $y$, paying these
drops and retaining all its old members except those transferred.
Complete to maximality. This preserves the saving and its weight,
and leaves the second Hilton–Milner class at $x$ and at least four
other marked centers untouched. That contradicts the seven-mark
theorem. No assumption on deletion costs after this change is needed.

Consequently each of the two classes at $y$ has $x\in Q$ or has
at least three retained ordinary points in $Q$. In the latter
case choose three of them, in the former choose any three ordinary
points. Among the $m-7$ ordinary points at least $9(m-11)$ triples
meet both chosen triples. The minimum occurs for disjoint triples
by inclusion-exclusion. Each such triple with $x,y$ receives both
classes at $y$ and both Hilton–Milner classes at $x$, against demand
three. This forces at least 81 excess memberships, more than the
room in every row.
