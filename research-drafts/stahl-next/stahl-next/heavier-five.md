# At most one double among five marked points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) at rank
five with exactly five marked points, **the weights are
$1^5$ or $2,1^4$**.

Every mark is [at most two](no-triple.md#theorem).
[Mass ten](double-ten.md#result) requires ten distinct
marks and [two doubles and three units](two-doubles-five.md#result)
are impossible. It remains to exclude three and four doubles.
By [rainbow ordering](rainbow-greedy.md#result) and the
[price through fifteen](unpaid-fifteen.md#theorem) we need
only $16\le n\le26$.

## How many centers have to be ordinary?

Take the [usual counts](mass-ten.md#the-first-count)
$j,d,a,u$ on maximal classes for total weight $W=8,9$.
All $u$ Hilton–Milner centers are ordinary by
[one-exception repair](repair.md#one-exception).
No class with four common points in its exceptions has
a [unit center](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).

Write $\ell$ for the number of the $a$ with at least three
exceptions. By [the double-center lemma](double-lists.md#result)
we have the following.

* At weight eight **at least $a-3$** of the $a$ classes
  have ordinary centers. This counts even the extra copies
  at a double, since no such extra copy is possible.
* At weight nine **at least $a-\ell-4$** of the $a$
  classes have ordinary centers and just two exceptions.
  We leave all longer lists unrestricted.

## Deleting without companions

Run `leancap-run python3 -B heavier_five.py`. The
[calculation](heavier_five.py) uses the
[total and local size test](paid-centers.md#replay) with
$u<n-12$. Otherwise delete $n-12$ of those classes and
their ordinary centers, padding by ordinary points. The
exceptions cost at most $n-12<42$, impossible by
[the matching bound](ten-losses.md#theorem). For each
returned profile let $c$ of the $j$ be classes with just
two exceptions at some point, necessarily zero below
eighteen. These counts are all made before restriction.

1. Apply the [test erasing all assignments](mass-ten.md#the-first-count)
   with $k=0$ and $f=\min(a,3)$ or $\min(a,8)$ respectively.
   This gives the most permissive test, since increasing $f$
   leaves fewer choices for further deletions and increases
   the number of lists charged.
2. Keep the marks. Delete $i$ Hilton–Milner classes and
   their centers for each $0\le i\le u$, padding to $m=n-i$.
   Use the [restricted charges](triple-mass.md#two-further-charges-under-restriction)
   with $i$ losses. For the $j-c$ small classes use the
   improved charge excluding two exceptions. At $m=n$ keep
   the [exact bound for two exceptions](triple-units.md#repeated-centers-and-companions)
   for the other $c$. Write $p$ for the extra charge units
   among $d$, one per list of length three and two per
   longer list. The room divided by $\delta_m$ bounds
   $\ell+p$ above.
3. After deleting all $u$, delete $h$ more classes from the
   ordinary centers guaranteed above, again padding with
   ordinary points. Take each positive $h$ through the
   guaranteed count, stopping at $m=n-u-h=12$. At weight
   eight allow $l$ of these to be long, the smaller of $h$
   and the current upper bound on $\ell+p$. At weight nine
   use only short lists, taking the upper bound on $\ell+p$
   for $\ell$ when computing the guaranteed count.
   Thus $u+2(h-l)+(m-4)l$ bounds the losses. The remaining
   room divided by $\delta_m$ now bounds $p$ and $\ell+p-l$.
   The key here is that **all paid classes still have to
   fit** on this smaller ground.
4. With the resulting bounds use the
   [sorted counts through four remaining classes](triple-units.md#charging-four-remaining-classes).

Here are the numbers excluded at each step, counting $c$
as part of the profile.

| $W$ | Erase payments | Hilton–Milner | Further ordinary centers | Sorted |
|---:|---:|---:|---:|---:|
| 8 | 8376 | 11096 | 2379 | 449 |
| 9 | 288 | 4574 | 1017 | 244 |

Every profile is excluded.
