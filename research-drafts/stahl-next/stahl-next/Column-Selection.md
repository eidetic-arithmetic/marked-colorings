# Choosing one marked extension on every row

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A simultaneous lower bound

Take $m\ge8$ points $V$ of total weight $w$ and a disjoint set $C$ of $t\ge m-6$ unit marks. Only use sites $A+i$ with $A$ a four-set of $V$ and $i\in C$. Suppose $m-4+w-j$ intersecting colors leave deficits $D(A,i)$ against demand $2+e(A)$, with $j=1$ or $2$. Then for **every** proper $C$-coloring $f$ of $KG(V,4)$,
$$
 \sum_A D(A,f(A))\ge L_j(m),\qquad
 \sum_{A,i}D(A,i)\ge t L_j(m),
$$
where $L_1(8)=35,L_1(9)=30,L_1(m)=27$ thereafter and $L_2(m)=70$.

Indeed disjoint rows select disjoint sites. Each original color on the selected sites therefore gives an intersecting four-family. Apply [rank-four distance](distance.md#theorem) for one saving. For two savings and $m\ge9$ apply [two-name descent](four.md#reduction) once, then [two savings](two-savings.md#theorem). The palette before descent has size $m-6+w>2+w$. At eight points each of the 35 complementary pairs lacks at least $j$ incidences directly. To construct $f$, order $m-7$ points, assign a row to its first such point if possible, and use one last column on the remaining seven points. Randomly permute the column names for the second bound.

Thus in the [pooled-link problem](Pooled-Links.md), where enough columns are available, one can eliminate conflicts without estimating monochromatic extensions. The proof uses all the selected rows. The [partial-domain construction](Link-Packing.md) cannot supply them for free.

## Deleting classes on the ordinary ground

At orders 16 through 27 with $z=6,7,8$ units put $N=n-z$. Keep $m$ ordinary points and $t$ columns as above. In any saving choose $N-m$ ordinary-centered classes with four or five leaves, deleting their centers and padding the deleted set arbitrarily. Select $2z-4$ additional distinct colors, each unused on these columns or having a four-set common to the exceptions at a marked center outside the columns. This leaves $m-5$ colors, so the removed classes must pay at least $tL_1(m)$.

Among the $p=n+z-m-4$ removed colors let $b$ be unused, $h$ others have at most one surviving use, and $a$ others have ordinary common four-sets. Each remaining class pays at most $g=\max(t,m-3)$ by [the column count](Fourteen-Columns.md#without-a-common-palette). A common four-set with one column mark leaves at most $m-3$ choices, one with more leaves none, and an ordinary one leaves at most $t$. Thus
$$
 gb+(g-1)h+(g-t)a\le gp-tL_1(m).
$$
One may count a class in only one discount. The same proof works for one further removed color with $p$ increased by one and $L_2$ in place of $L_1$.

At order 27 with six units this gives the following necessary conditions for eight additional colors. The table uses the smallest allowed column count.

| Ordinary points retained | Columns | Ordinary classes selected | Necessary condition |
|---:|---:|---:|---|
| 8 | 2 | 13 | $5b+4h+3a\le35$ |
| 9 | 3 | 12 | $6b+5h+3a\le30$ |
| 10 | 4 | 11 | $7b+6h+3a\le25$ |
| 11 | 5 | 10 | $8b+7h+3a\le9$ |
| 12 | 6 | 9 | impossible since $9\cdot17<162$ |

In particular with eleven ordinary classes, five HM, **at most seven** additional colors qualify on any four columns. With twelve ordinary classes and seven HM the same holds on any three columns. With thirteen ordinary classes and nine HM it holds on any two. These statements require no common facet palette. The four-column test in [the earlier note](Fourteen-Columns.md#without-a-common-palette) used twelve ordinary classes with five HM.

At every order in the range and all three supports, selecting $N-11$ ordinary classes with four HM suffices for at most $2z-5$ additional colors on five columns, whenever $N\ge11$. Indeed $8p-135\le25$ at $n=27,z=8$ (here $p=20$), so three HM alone save only 21 in that last case. Three suffice when $n+z\le34$.

These tests constrain coexistence. They do not force the requisite number of unused colors or ordinary centers.
