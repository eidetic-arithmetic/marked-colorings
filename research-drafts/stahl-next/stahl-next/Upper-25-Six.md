# Weight six forces a four-extension choice

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure on $17\le n\le25$ points of mass six,
take maximal classes. **Some deficient four-set has no five-extension
choice.** Its best additional choice then has
[exactly four extensions](Upper-25-Deficient.md#theorem).

## Multiplicity at marked centers

Count maximal classes with four transversal pairs centered at marked
points. These pairs have a common center $x$ and four leaves $Q$.
All exceptions at $x$ contain $Q$. With five marks and one double
there are no such classes, by
[the five-mark theorem](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark)
and [repair](repair.md#exceptions-through-a-common-trace) at a double.
There is no marked Hilton–Milner center either, since it needs five
other marks.

With six unit marks $B$ the following bounds hold in the **given**
saving. Count by distinct marked center, allowing zero counts.

* With a marked Hilton–Milner class at $x$, there is no second such
  class. All four-pair classes centered at marks are centered at $x$
  or at **one** other mark, with **at most one class** at the other
  mark.
* Without a marked Hilton–Milner class there are at most three such
  centers. If three, at least one has multiplicity one.

For the first claim use the [six-mark center bound](two-hm.md#theorem)
and the [witness theorem](Fourteen-Columns.md#a-witness-outside-the-ordinary-restriction).
The six facets of $B$ have a common exact palette by
[one-exception repair](repair.md#one-exception), so no marked pair
can occur as a transversal pair twice. By
[moving the center](moving-hm.md#theorem) every four-pair class
at another marked center $y$ has the same four leaves $B-\{x,y\}$,
and at most one such $y$ is possible. This proves the first claim.

For the second claim, if every such $Q$ has an ordinary point apply
[the three-pencil theorem](Three-Pencils.md#theorem). Otherwise take
a class at $x$ whose $Q$ is entirely marked. Turn this class into a
Hilton–Milner class at $x$ by the [choice lemma](ordinary-paths.md#a-choice-at-six-marks).
Every four-pair class centered at a point $y\in Q$ retains its four
forced pairs in this change. Indeed every addition to a processed
color contains $Q$, so no site through $y$ is dropped. In a maximal
completion a pair with all its extensions present is still a
transversal pair, since a member missing it would miss some extension.
Thus each such class remains a four-pair class, as a second marked
Hilton–Milner class is impossible. The first claim allows only one
class in total centered anywhere in $Q$. Apart from $Q$ there are
only $x$ and one other mark. This proves the second claim without
using any conflict estimate in the changed saving.

## A four-pair class with a conflict

If such a class has deletion cost $d=1$ in the
[five-extension record](Upper-25-Exterior.md#the-rank-bound), it
has at most **four exceptions**. Every record meets all four pairs,
so in a disjoint pair of records one must be $Q$. Its unique
disjoint member contains $x$, and all exceptions must meet this
member. Thus the point added to $Q$ has at most four choices.

## Deletion bill

Suppose every deficient four-set admits a five-extension choice.
Then [the conflict count](Upper-25-Mass.md#pricing-the-original-conflicts-on-a-smaller-ground)
gives $\sum d\ge126$. As at [weight seven](Upper-25-Seven.md#theorem)
first delete the ordinary Hilton–Milner classes with their centers
and padding, leaving $13\le m\le25$ points, $m-3$ classes and
at most $25-m$ losses. Use the same counts $h,a,c,j$, with
$j=m-3-h-a$, and the same
[capacities and sum $D_l$](Upper-25-Seven.md#sharper-size-bounds).

At each marked placement as above, drop $u$ ordinary-centered
four-pair classes and delete their centers, padding with ordinary
points to $u$ deletions. Optionally also delete one marked unit,
dropping the $b$ Hilton–Milner and $q$ four-pair classes there.
Write $p=0,1$ for this option, $l=m-u-p\ge12$, $z=\min(c,u+q)$.
The room must be nonnegative:
$$
\begin{aligned}
 &D_l(j,126-c)+(h-b)T_5(l)+(c-z)P_l+(a-u-q-c+z)T_4(l)\\
 &\quad +25-m+b+4z+(u+q-z)(l-4)-\binom l5-(6-p)\binom{l-1}4 .
\end{aligned}
$$
Indeed, with the actual number of dropped four-pair classes having
$d=1$ in place of $z$, this is the
[previous bill](Upper-25-Seven.md#deleting-centers) with their losses
reduced to four as just proved. Increasing this number to $z$ is
permissible since $T_4(l)-P_l\ge l-8$.

Run `leancap-run python3 -B upper25_six.py` for the
[replay](upper25_six.py). Test all $u$ for each permitted placement
of the marked four-pair classes, first without and then with the
marked deletion. In the latter test try each marked center in turn.
The zero placement covers the case with a double.

| $h$ | Counts $(m,a,c)$ before the extra deletions | Placements after ordinary deletions | After marked tests |
|---:|---:|---:|---:|
| 0 | 645 | 42801 | 0 |
| 1 | 801 | 9208 | 0 |

This proves the contradiction.
