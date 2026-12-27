# Eighteen points in every fold

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For $q\ge1$ and $0\le r\le4$, the price of demand
$5q-r+e(S)$ on the five-sets of eighteen points, with any
nonnegative integral point weights of sum $W$, is
$$
                         18q-2r+W .
$$
In particular $\chi_{11}(KG(18,5))=46$ and
$\chi_6(KG(18,5))=28$.

## Proof

By [the uniform reduction](five.md#theorems) and
[the result through seventeen](Seventeen.md#theorem)
a first uniform failure at eighteen could occur only at
$r=4$. Take a minimum-mass first failure. On the complement of
a [deficient four-set with no five-extension choice](Upper-25-Five.md#theorem)
there are fourteen points. [Singleton deletion](Seventeen.md#what-the-prescriptions-must-do)
leaves at least fourteen, so it leaves exactly fourteen.
By [the adaptive bound](Upper-25-Adaptive.md#theorem) there are
three units of weight, seven unprescribed names and five
prescriptions of sizes $23444$ or $24444$.

Each point $y$ is in at least $1+e_y$ prescriptions. A
prescription can only serve sites containing it. Thus the
seven names must cover one plus the site weight, less the
number of prescriptions contained. This contradicts the
[fourteen-point exclusion](Upper-25-Fourteen-Pair-Triple.md#the-three-profiles-on-fourteen-points).
The key step there is to order seven names so the
[ridges crossed when flipping their signs](Upper-25-Fourteen-Pair-Triple.md#choosing-the-order)
are all missing, even though two row symbols have both signs.
This proves the uniform assertion. For the weighted assertion
add stars to complete every weight to the maximum, as at
[seventeen](Seventeen.md#exhaustion-at-thirteen).

## The remaining fifteen profiles

At every larger first failure, take any such deficiency.
Its residual order $l$ is at least fifteen by the same argument.
Use the [adaptive replay](Upper-25-Adaptive.md#replay) including
the two-column majority step. A further [seven profiles with
$t=a+3$](Upper-25-Unmarked.md#theorem) are impossible, since
a large class centered at a mark saves enough to color an
ordinary stable graph below its chromatic number. Assigning
the large classes at unmarked points instead leaves too few
losses on eleven or twelve points.

This leaves the following cases, with residual weight $a$,
prescription count $t$ and $z=l-5+a-t$ unprescribed names.

| $l$ | $a$ | $t$ | $z$ | Prescribed sizes |
|---:|---:|---:|---:|---|
| 15 | 3 | 5 | 8 | 24444, 33444, 34444, 44444 |
| 15 | 4 | 5 | 9 | 34444, 44444 |
| 16 | 3 | 5 | 9 | 34444, 44444 |
| 16 | 4 | 5 | 10 | 44444 |
| 16 | 4 | 6 | 9 | 224444 |
| 17 | 4 | 6 | 10 | 234444 |
| 18 | 4 | 6 | 11 | 244444, 334444 |
| 19 | 4 | 6 | 12 | 344444, 444444 |

Thus $a=3,4$ and $t=5,6$ throughout. The tests at fold eleven
for $19\le n\le25$ are joint first-failure tests. A row at
residual order $l$ can occur only for $n\ge l+4$.
