# Two restrictions at a triple mark

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A minimum-mass first failure at fourteen points has **no weight
above two**. Thus a sufficient test for the last rank-five
residue at this order is
$$
                    \chi_{11}(KG(14,5))=34 .
$$

By the [weight-four exclusion](fourteen-centers.md#result)
and [six-list calculation](six-centers.md#a-triple-mark-at-fourteen)
we need only exclude a weight three at $x$ and $q=4,5,6$ unit
marks. Use its 24 rows $(q,j,p,r,u)$ for maximal classes.
There are $j$ small classes of size at most 550 and $p+r+u$
large classes. Those at $x$ number $p$ and those elsewhere
are $r$ with several exceptions and $u$ Hilton–Milner classes.
The large classes have at most ten exceptions each. In all rows
$r+u=q$ or $q+1$.

Call a center surplus if it centers more large classes than its
weight. At most one point is surplus, and then only by one, by
[deleting two points](six-centers.md#a-triple-mark-at-fourteen).
Indeed all pairs have total weight at most four and ordinary
points exist. We will first exclude any surplus outside $x$.

## What a restriction to thirteen can retain

For a maximal intersecting family $F$ on fourteen points remove
one point $v$, writing $F'$ for the restriction. Write
$L'=495-|F'|$.

**A small class has $L'\ge86$.** In fact, if $L'<90$, then it has
at most three exceptions on the retained ground at a point of
maximum degree there.

To prove this, suppose $|F'|>405$. Take a point $y$ of maximum
degree in $F'$ and the $g$ exceptions off $y$. The [thirteen-point
diversity bound](large-thirteen.md#the-cost-of-each-group-of-exceptions)
gives $g\le9$. Write $D_i$ for the number of $i$-sets off $y,v$
disjoint from at least one of these exceptions. Then
$$
                  L'\ge\max(D_4-g,\ 165-D_3).
$$
The first bound counts forbidden members at $y$. For the second,
each of the $220-D_3$ triples meeting every exception gives a
member of $F$ by adjoining $y,v$, by maximality on **fourteen**
points. Now use $|F|\le550$. This also rules out $g=0$.
For $1\le g\le9$ and $D_4-g<90$ run the same 1204-prefix
[exception enumeration](large_thirteen.py), measuring $D_3$
as well. The maximum on the right is always at least 86 and
reaches 90 for $g\ge4$. See `restriction` in
[retained_fourteen.py](retained_fourteen.py).

For a large nonstar whose center $y$ survives, the bounds needed
are
$$
       L'\ge34,\qquad
       L'\ge53\ \text{with several exceptions},\qquad
       L'\ge63\ \text{if no four-set is common to the exceptions}.
$$
Here all exception conditions refer to the original family.
When all survive, the same enumeration gives these bounds for
up to nine exceptions. Ten cost at least 90 by the shadow bound.
If one exception uses $v$, its other four points forbid 70 members
through $y$ on the restriction. At most nine exceptions remain.
Two different such four-sets forbid at least $140-35=105$.
With only one such four-set and no common quadruple, a retained
exception misses one of its points. Using this point together with
three of the other six points off the exception forbids at least
20 additional members. This proves all three inequalities.
The $p$ classes at $x$ satisfy the last condition by
[one-trace repair](repair.md#exceptions-through-a-common-trace).

## A surplus away from the triple mark

Suppose $v\ne x$ is surplus. Put $c=1+e_v\in\{1,2\}$. Delete
$v$ and all $c$ large classes there, including $h$ Hilton–Milner
classes. Their exceptions cost at most $h+10(c-h)$ losses. The
remaining palette is one short on thirteen points. Since the
shortfall from star size has budget $4\cdot495-1287=693$
plus those losses, the $j$ small classes must satisfy
$$
 \sum_{\rm small} L'
 \le B=693+h+10(c-h)-63p-34(u-h)-53(r-c+h).                 \tag{1}
$$
We have $p\le3$. When $q=4$ and $u>0$ every Hilton–Milner
center is ordinary by [single-exception repair](repair.md#one-exception),
so $c=1$.

If $r+u=q$, the table with $p\le3$ gives $j=5$ and $B<430$,
impossible. Now let $r+u=q+1$. Every point other than $x,v$
centers exactly its weight in large classes.

**A small class with $L'\le111$ has at most 121 members avoiding
both $x$ and $v$.** Complete its restriction to a maximal
intersecting family on thirteen. Take a point $y$ of maximum
degree. By the [second thirteen-point table](thirteen.md#a-table-for-the-next-classes),
there are at most 121 exceptions there and either at most eight
exceptions or a pair contained in all but at most two. A star
satisfies the conclusion as well.

Suppose $y\ne x$. Delete $v,y$, the $c$ classes at $v$,
the $e_y$ large classes at $y$, and the small class. At most
three original large classes are involved. Their exceptions
give [admissible lists](six-centers.md#a-matching-lemma) on
twelve points. The other lost payments lie in the additional
eight sites or through one prescribed pair with at most two
extra sites. If the pair is needed, it lies off $y,v$. In
both cases the matching lemma gives at most five losses on
one matching, contradicting the [six-loss theorem](six-losses.md#theorem).
Hence $y=x$ and the asserted bound follows.

On the twelve points off $x,v$ the remaining large classes
centered there number $q-e_v$, exactly the mark mass on this
ground. They supply at most $330(q-e_v)$ by Erdős–Ko–Rado.
The classes centered at the two omitted points can supply at
most $10(p+c)\le50$ memberships. So the $j$ small classes
must still cover at least **742** incidences there. If $t$ of
them have $L'\le111$, then
$$
        121t+330(j-t)\ge742,\qquad
        \sum_{\rm small}L'\ge86t+112(j-t).
$$
The two bounds contradict (1) in every case.

| $j$ | Largest $B$ | Upper bound on $t$ | Required charge |
|---:|---:|---:|---:|
| 4 | 388 | 2 | 396 |
| 5 | 451 | 4 | 456 |
| 6 | 505 | 5 | 542 |
| 7 | 559 | 7 | 602 |

## A cycle for the remaining classes

Now $r+u=q$, with every mark off $x$ paid by one large class
centered there. Only $(j,p)=(4,4),(5,3)$ remain. At $q=4$
we must have $u=0$. At $q=5$ each Hilton–Milner exception
consists of all five marks other than its center and in
particular contains $x$.

Replace each large class by its star, allowing one loss per
exception. In the four-class case delete $x$ too. This leaves
the $j$ small classes facing ordinary demand on $9+j$ points.
There are no Hilton–Milner losses when $j=4$.

Use the [full exception table](link.md#keeping-the-number-of-exceptions-in-the-price-table).
For a large class outside Hilton–Milner keep a lower charge
$715-|F|$, an upper count $g$ of exceptions and a lower bound
on the size of their common trace. The three-exception check
in [heavy.py](heavy.py) includes common trace size two at
fourteen. Omit four-leaf cases at $x$. Discard rows dominated
by one with no greater charge, no fewer possible exceptions
and no larger required trace. Only take combinations reaching
the size requirement, so the charges plus $69u+165j$ are at
most $5\cdot715-2002=1573$.

For each class prescribe its common trace if of size at least
two, or prescribe the $g$ sites separately. We may split even
a group with a common trace. Drop vanished groups or extra
sites. For example at $q=4,j=4$ there are four triples and
four quadruples, each representing two exceptions. Split one
triple into its two sites. The [linear forest schedule](five.md#a-general-cycle-lemma)
then works. In general the enumeration finds a schedule in
every row.

| $q$ | $j$ | $r$ | $u$ | Combinations |
|---:|---:|---:|---:|---:|
| 4 | 4 | 4 | 0 | 1 |
| 5 | 4 | 0 | 5 | 85 |
| 5 | 4 | 1 | 4 | 46 |
| 5 | 4 | 2 | 3 | 1 |
| 5 | 5 | 0 | 5 | 15 |
| 5 | 5 | 1 | 4 | 1 |

On the resulting cycle every stable five-set is paid. Schrijver's
theorem requires $(9+j)-8=j+1$ colors, a contradiction.

Run `leancap-run bash replay-six-centers.sh`, the
[matching check](six-losses.md#theorem), `python3 -B thirteen.py`
and `python3 -B retained_fourteen.py`. The combined [five.py](five.py)
includes the thirteen-point table and the weight calculations.
