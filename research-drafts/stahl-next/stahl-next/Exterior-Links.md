# The same conflict cost on every restriction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A link bound in arbitrary rank

Take the [extension records](Upper-25-Exterior.md#the-rank-bound)
of a maximal intersecting family $F$ of $k$-sets. Keep its
transversal $(k-1)$-sets and any selection with exactly $k$
extensions. Let $d$ be the minimum number of records to delete
for intersection. For **every** set of $m\ge2k-1$ points and
any one point $x$ in it, the number of members inside it
containing $x$ is at most
$$
 d+U\left(k-1,\binom{2k-2}{k-1}-d\right),                    \tag{1}
$$
where $U$ is the [colex sum](Upper-25-Tradeoff.md#theorem) with
$b=m-2k+1$. Use the **original** value of $d$, even when none
of the disjoint pairs survive intact in the restriction.

Indeed use generic vectors in dimension $2k-2$ for the entire
ground. By [the bound off a point](Upper-25-Exterior.md#omitting-a-point)
there are $d$ independent products on active records missing $x$.
Each such record is disjoint from only one member of $F$. Remove
any of those members present in the restricted link, at most $d$
in all. After stripping $x$, all remaining members meet each of
the $d$ records. The exterior pairing of two $(k-1)$-fold products
is perfect in this dimension. Thus their rank is at most
$\binom{2k-2}{k-1}-d$. Apply the [shadow bound](Upper-25-Tradeoff.md#from-exterior-rank-to-a-shadow)
on the $m-1$ available points and restore the removed members.
No enlargement on a smaller ground is used.

Here are some rank-five caps. A column is indexed by $m$ including
the center. The bounds decrease weakly down each column.

| $d$ at least | 16 | 15 | 14 | 13 | 12 |
|---:|---:|---:|---:|---:|---:|
| 1 | 1036 | 792 | 590 | 426 | 296 |
| 2 | 917 | 709 | 535 | 392 | 277 |
| 3 | 882 | 682 | 515 | 378 | 268 |
| 6 | 756 | 593 | 455 | 340 | 246 |
| 7 | 721 | 566 | 435 | 326 | 237 |
| 10 | 679 | 533 | 410 | 308 | 225 |
| 16 | 546 | 438 | 345 | 266 | 200 |
| 20 | 469 | 378 | 300 | 234 | 179 |
| 26 | 420 | 339 | 270 | 212 | 164 |
| 35 | 399 | 321 | 255 | 200 | 155 |
| 36 | 280 | 238 | 200 | 166 | 136 |
| 40 | 203 | 178 | 155 | 134 | 115 |
| 55 | 133 | 121 | 110 | 100 | 91 |
| 70 | 70 | 70 | 70 | 70 | 70 |

For instance, if $d\ge16$ every fifteen-point restriction has
at most 671 members. A [larger restriction](wide-fifteen.md#theorem)
would have a degree at least 448 in the triangle case, or at
least $672-55$ otherwise. The same $d$ bounds each fourteen-point
restriction by 517 using [the analogous dichotomy](wide-fourteen.md#theorem)
and degree at least $\lceil2\cdot518/3\rceil=346$ in a triangle.

## A lower bound from all projections

At sixteen [five units are the only case](Distinct-Leaf-Centers.md#result)
left in a minimum-mass first failure. In that case **every maximal
class has at least 547 members**. The [joint bills](Distinct-Leaf-Centers.md#the-joint-bill)
alone already give 509.

Indeed fix a small class and any one of the joint deletions of $i$
excess points. It survives as a named restriction even if empty.
In a given placement let $R$ be the remaining room for this deletion.
The bills charge small classes as if their sizes were at most the
following caps, with a specified number of smaller caps. To lower
bound the size of a single class put it first among the smallest.

* At $i=0$ the smallest cap is 799. The charge at $j=5$ is
  $4\cdot97+40$ or $4\cdot97+2\cdot40$, according as one or two
  of the four caps 839 have been lowered to 799. The same accounting
  applies to the other [original charges](Lower-Units.md#original-and-projected-bills).
* At $i=1,2,3$ the caps are 731, 558, 413. If any
  [failure is required](Lower-Units.md#short-lists-in-the-selection-argument)
  the smallest cap is 671, 516, 389 respectively, including
  [four failures at surplus three](Trace-Completion.md#one-more-center-with-arbitrarily-many-unpaid-units).

Thus the original size is at least the smallest cap minus $R$.
Take the maximum over deletions for the same placement and then
the minimum over the five-unit placements. The results by number
$j$ of small classes are

| $j$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| Size at least | 509 | 602 | 597 | 573 | 519 | 553 | 697 |

Dropping [the excluded placements](Distinct-Leaf-Centers.md#five-units-with-two-ordinary-excesses)
with $(j,r)=(9,2)$ or with $j=5,r=3$ and two ordinary excesses
raises the overall minimum to 547. Run `python3 -B exterior_links.py`
for [the table and iterations](exterior_links.py).

## What a single repair must cost

Use [one choice per deficient four-set](Lower-Nine.md#choosing-a-single-repair).
A class of size $f\le799$ requires at least
$\lceil(1187-f)/25\rceil\ge16$ deletions. If all its chosen repairs
have five extensions, the [one-pair estimate](Upper-25-Tradeoff.md#theorem)
now forces **no transversal pair at all**. Moreover (1) gives maximum
degree at most 546, and the global estimate there gives $d<55$.
The unresolved possibilities include classes with no transversal
pair and classes required to accept some four-extension choices.
The [eleven-point overlap](Five-Lift-Eleven.md#theorem) is necessary
for the latter when five-extension choices are preferred.
