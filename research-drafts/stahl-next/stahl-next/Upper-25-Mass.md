# Five-extension conflicts at large mass

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take a minimum-mass first failure at any order $17\le n\le25$,
with maximal classes. Let $W$ be the total weight and $h$ the
number of Hilton–Milner classes centered at marks, counting copies.
Write $D$ for the number of deficient four-sets **without any
five-extension choice**. The following bounds hold.

| Hypotheses | $D$ at least |
|---|---:|
| $W=10$ | 20 |
| $W=9$ | 15 |
| $W=8$ and $h\le3$, in particular with a double | 5 |
| $W=7$ and three Hilton–Milner classes at one marked center | 20 |
| $W=8$ and three Hilton–Milner classes at one marked center | 50 |
| $W=9$ and three Hilton–Milner classes at one marked center | 88 |

At each counted four-set the best extension count in an additional
class is [exactly four](Upper-25-Deficient.md#theorem). In
particular if five-extension choices suffice throughout a saving of
mass at least eight, the only remaining case is **eight unit marks
with four or five marked Hilton–Milner classes, no three at the
same center**.

## Pricing the original conflicts on a smaller ground

For each class $F$ let $d_F$ count the minimum deletions from
its transversal four-sets together with **all** its four-sets
having exactly five extensions, to make this record intersecting.
As [at sixteen](Exterior-Spectrum.md#theorem), the
[transversal counts](Upper-25-Cores.md#theorem) and the
[loss at rank four](Multiple-Loss.md#theorem) imply
$$
                             D\ge126-\sum_F d_F.                \tag{1}
$$
Every Hilton–Milner class has $d_F=0$ by its five transversal pairs.

Here is a further bound on the size retained from a class on any
$m\ge12$ points. Let $t$ be the number of transversal pairs of the
**original** class contained in those points. Use the
[capacities $T_t(m)$](five.md#normalization-and-capacities) and
$L_m(t)=\binom{m-1}4-\binom{m-1-t}4$. For a non-Hilton–Milner
class charge at most $T_4(m)$ members by the
[retained-pair theorem](retained-five.md#theorem).

If $d=d_F>0$, there is no triangle of transversal pairs. Use
$T_0(m)$ when $t=0$. For $t>0$ we need
$$
 t\le4,\qquad d\le\binom{8-t}{4-t},\qquad
 |F[U]|\le\min\{T_t(m),\ L_m(t)+B(m,t,d)\},                    \tag{2}
$$
where $U$ is the retained set and $B$ denotes the right hand side
of [the two-part estimate](Upper-25-Tradeoff.md#theorem), equation
(2) there, with $n=m$.

For the last bound take the $t$ surviving pairs and apply the
[matching proof](Upper-25-Tradeoff.md#using-the-witnesses) on the
original ground. Its $d$ matched pairs and both lists of independent
exterior products are unchanged. In each part of the restricted class
drop whichever of the $d$ witnesses occur there. Every remaining member
still annihilates all $d$ products. The rank calculation uses all original
points in dimension $8-t$, and only the final shadow estimate uses
the $m-1-t$ points left after excluding the common center and leaves.
Thus the same $d$ enters (2) even if none of the original witnesses
survives.

For each $d>0$ maximize these bounds over the permitted $t$ and
cap the result by the [recursive spectral estimate](Exterior-Spectrum.md#recursive-size-bounds)
$S_m(d)$. Denote the result by $C_m(d)$ and use $C_m(0)=T_4(m)$.
The replay checks that these capacities are nonincreasing for all
$12\le m\le25$. To speed up the spectral recurrence, start the size
search at most at $mS_{m-1}(d)/(m-5)$ by averaging single-point
deletions. When a candidate degree $M$ violates the shadow test,
jump to $\binom{m-1}4-K(f-M,m-6,4)$. All intervening smaller degrees
also fail by monotonicity of the shadow.

## Removing ordinary centers

Drop all Hilton–Milner classes centered at unmarked points. Delete
their centers and pad with unmarked points to one deletion per class.
The number of these classes is less than $n-12$. Otherwise take
just $n-12$ of them, leaving a saving on twelve points with at most
thirteen losses, impossible by [ten losses on every matching](ten-losses.md#theorem).
There are enough unmarked points because $W\le10$.

Thus $m\ge13$ points remain and $m-9+W$ classes, of which $h$
were originally Hilton–Milner. The missing payments number at most
$n-m\le25-m$. In the last three rows of the theorem also delete
the marked center of the three copies and drop those classes, at
cost at most three. Such a center has weight one by
[repair](repair.md#one-exception). Write $l,w,a$ for the new order,
weight and surviving Hilton–Milner count, and $b$ for the loss
allowance. They are $(m,W,h,25-m)$ in the first test and
$(m-1,W-1,h-3,28-m)$ in the second. In either case the number of
other classes is $j=m-9+W-h$.

For $j$ such classes let $P_l(j,s)$ maximize the sum of $C_l(d)$
with total deletion count $s$. Start with $P_l(0,0)=0$ and other
empty entries impossible, then take
$$
 P_l(j,s)=\max_{0\le d\le\min(70,s)}
              (C_l(d)+P_l(j-1,s-d)).
$$
The original sum of all $d_F$ is bounded by the largest $s$ with
$$
              P_l(j,s)+aT_5(l)+b\ge\binom l5+w\binom{l-1}4 .
$$
This comparison still counts the original conflicts of every
non-Hilton–Milner class when the restriction is empty.

Run `leancap-run python3 -B upper25_mass.py` for the
[integer replay](upper25_mass.py). Maximizing over $13\le m\le25$
gives the following upper bounds. In the last three columns the
extra center is deleted.

| $W$ | 8 | 9 | 10 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|
| $h$ at most | 3 | 6 | 9 | 3 | 6 | 7 |
| $\sum d_F$ at most | 121 | 111 | 106 | 106 | 76 | 38 |

To see that these cases suffice, use [the marked copy bounds](marked-copies.md#result)
and [the ten-mark version](Ten-Units.md#why-ten-marks-still-give-blocks).
At weight eight with a double we have seven marks, so $h\le3$.
For weight nine only nine unit marks could give $h=7$. With
no triple center there would have to be three double-copy centers
and one single-copy center. By [the block rules](marked-copies.md#blocks-and-multiplicities)
the double-copy centers lie in distinct blocks. At least two of
these blocks then have just one center, requiring identical
exceptions on the five noncenters, which is impossible. Likewise
on eight units, $h=6$ without a triple center would require three
separate double-copy blocks, again impossible. The table and (1)
give the theorem.
