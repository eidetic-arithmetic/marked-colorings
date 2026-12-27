# Forced colors on shorter traces at sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $V$ have sixteen points with nonnegative integer weights $e_i$ of
sum $W$. Suppose $7+W$ intersecting families cover each five-set $S$
at least $1+e(S)$ times. Write $c(X)$ for the number of these families
whose every member meets $X$. In particular a maximal such family
contains every five-set extending $X$.

**For every four-set and triple,**
$$
            c(X)\ \ge\ |X|+e(X)-4.                         \tag{1}
$$
In a [minimum-mass first failure](heavy.md#theorem), (1) holds at
**every** size up to five. Thus the smaller-trace conditions in the
[leading coefficient problem](radius-core.md) follow from the
five-set demands here.

There is a local consequence for arbitrary weights. On twelve points
$Y$ at most $7+e(Y)$ classes are nonempty. If equality holds,
**any four** nonempty restrictions must together retain at least ten
members on every perfect matching of $Y$. On eleven points $Z$
any four nonempty restrictions must together have at least 85 members.
Indeed $V\setminus Z$ uses at least $1+e(V\setminus Z)$ classes,
leaving at most $6+e(Z)$ nonempty on $Z$. In the two cases delete
the four and use [ten losses](ten-losses.md#theorem) or
[85 losses](losses-eleven.md#theorem), padding with empty classes
if necessary.

## Opposite sites and common points

Prove (1) by descending size, starting from the hypothesis at size
five. Put $X=V\setminus Y$, $m=|Y|$, $w=e(Y)$ and let the number
of nonempty restrictions to $Y$ be $N=m-9+w+p$. Equivalently
$$
              c(X)=|X|+e(X)-p.
$$
Suppose $p\ge5$. The core of a nonempty restriction is the
intersection of its members. Thus for each $y\in Y$ the number
$d_y$ of cores containing $y$ is $c(X+y)-c(X)$, so
$$
                    d_y\ge p-3+e_y.                     \tag{2}
$$

At $p=5$ at least one restriction has empty core. Otherwise replace
each restriction by a star at **any** of its common points. The center
counts minus weights sum to $m-4$, and the five smallest entries
sum to at least one. The fifth is at least one, so all later entries
must equal one and no entry exceeds one. Yet choosing a fixed $y$ for
every class whose core contains $y$ gives an entry at least two by (2).

Write $A=\binom{m-1}4$. A restriction with core size $t$ has size at
most $A$ by Erdős–Ko–Rado, and for $t\ge2$ it costs at least
$A-\binom{m-t}{5-t}$ in shortfall from $A$. Let $T$ be the sorted
list of core sizes at least two. Total size and (2) give
$$
 \sum_{t\in T}\left(A-\binom{m-t}{5-t}\right)
    \le (m-9+p)A-\binom m5,\qquad
 \sum_{t\in T}(t-1)\ge m(p-3)-(m-9+p)+z,                \tag{3}
$$
where $z$ counts the empty cores.

For $m=12,13$ these inequalities exclude $p\ge6$. For $p\ge7$
charge at least $(A-1)(t-1)/4$ in the first inequality. The
contradiction holds at seven and increases thereafter. Check six in
[lower16_cores.py](lower16_cores.py) by listing core sizes from
two through five with repetition up to the size limit from the
first inequality.

At $p=5$ use $z\ge1$. For $m=12,13,14$ the numbers of lists $T$
passing (3) with this allowance are 17, 40 and 83 respectively.
There are at least five entries. The last five dominate one of
$$
          (4,4,4,4,4),\quad (2,4,5,5,5),\quad
          (3,4,4,4,5),\quad (3,3,4,5,5)                  \tag{4}
$$
componentwise. Designate the corresponding five classes.

## Reducing to twelve points

If we can delete $m-12$ points $D$ of $Y$ so that at least
$m-12+e(D)$ **other** classes have cores meeting $D$, drop those
classes and the designated five. This leaves $3+w-e(D)$ classes.
The designated restrictions on the twelve points are each contained
in the extensions of a trace of the indicated size in (4), or empty.
Choose a subtrace of the core, using an arbitrary trace of the required
size for an empty list.

Five four-sets cost at most 40 sites, below
[42](ten-losses.md#theorem). For the second and third rows hit the
first trace by a matching edge and the second by the same or a disjoint
edge. A four-set has at most four retained extensions, so at most
nine sites survive. Two triples also admit equal or disjoint edges,
settling the last row. Each alternative contradicts ten losses on
every matching.

At $m=12$ this applies directly. At $m=13$ some point $y$ occurs in
at most one designated core since $25<2m$. The other cores contain
$y$ at least $1+e_y$ times. This proves the arbitrary-weight assertions.

## Two deleted marks

For the remaining sizes use a minimum-mass first failure on sixteen
points. By [the weight restriction](one-double.md#theorem) and the
exclusions at [ten](Sixteen-Triangles.md) and
[nine](Opposite-Repairs.md#mass-nine-is-impossible-at-sixteen),
$W\le8$ with at most one double and at least five marked points.
The only possible violation is a pair $X$ consisting of the double
and a unit, with $c(X)=0$. Thus $m=14$, $p=5$, and $3\le w\le5$
unit marks remain.

Assign each undesignated class with a nonempty core to any point
of its core. If the sum of positive excesses of assignment counts
over weights reaches two, take two excess assignments and delete
their points, padding to two points with an ordinary point as needed.
The preceding reduction applies. Hence $z\ge4$, since the number
assigned is $5+w-z$. At $z=4$ every mark must receive an assignment
under **every** choice. Thus at least $w$ of the cores are singletons,
one at each mark. There must be an undesignated core of size at least
two. Otherwise at least three points in at most one designated core
each have at least $1+e_y$ singleton assignments by (2), since $28-25=3$.

We refine (3). Every nonempty restriction with empty core costs at
least 69 by Hilton–Milner. A singleton core costs at least 126.
Indeed the [original classes are nonstars](heavy.md#theorem).
An original member missing the common point uses at least one of
the two deleted points. The at most four points of its projection
forbid at least $\binom94$ sets at the common point.

In the same checker let $s=10+w-|T|-z$ be the number of singleton
cores. Use (3) at the actual $z\ge4$ with $|T|\ge6$, $s\ge0$,
and $s\ge w$ if $z=4$. Deduct $69z+126s$ from the budget in (3).
There are 7, 7 and 4 rows for the three weights. Every row has
six cores of size at least two, dominating
$$
              (3,5,5,5,5,5)\quad\text{or}\quad(4,4,5,5,5,5).
$$
The remaining budget is less than $4(165-69)$. At most three
empty-core classes can therefore have size at most $715-165=550$.
Each other empty-core class admits a center missing at most ten
members, by maximal extension and the
[fourteen-point size bound](fourteen-centers.md#four-large-classes-on-one-matching).

Assign these additional classes at such centers. Together with
the singleton cores there are at least $s+z-3=1+w$ assignments.
Choose a point $y$ with more assignments than weight and take
$1+e_y\le2$ of them. Delete $y$ and a further ordinary point.
Drop the chosen assignments and the six large cores to leave
$3+w-e_y$ classes on twelve points. The choices at $y$ cost at
most twenty sites. The six others cost a triple and five sites,
or two four-sets and four sites. Both contradict the
[mixed matching bounds](mixed-lists.md#theorem). This proves (1).

Run `python3 -B lower16_cores.py` with Python 3.10 or later for
the comparisons.
