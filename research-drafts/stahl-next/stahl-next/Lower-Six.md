# Counting colors on the first three layers at six units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The [stronger four-deletion theorem](Verification-December26.md#any-four-names-cost-at-least-222-lower-incidences)
uses the same first-failure hypotheses and maximal classes. It gives
**222** lower-layer losses across the twelve orders, using a shared
bill for different layers on eleven ordinary points. At sixteen the
[sharp diagonal argument](Diagonal-Loss.md#the-pair-layer-of-a-five-set-saving)
gives **361** for this deletion on the two-mark layer alone.

## Five residual names are impossible

Let a minimum-order, minimum-mass first failure have six unit marks and $m$ ordinary points. At order 27 use the preferred saving of the endpoint theorem throughout. In **every trimming**, the sites with at most two marks use at least $m-1$ distinct colors, for $10\le m\le21$. The [order-27 theorem](Common-Realization.md#twenty-colors-cannot-carry-the-lower-layers-at-27) gives $m$ at the last order. Here is one argument for the other eleven orders. It makes no assumption on the support of the remaining names or the order of decoding.

Consequently at most four names remain after [degree-three extraction](Common-Realization.md#three-observations). Indeed the budget is $m+3$, and all the first three layers have demand at most three. This excludes **every** nonempty remainder except four, since a positive residual demand is at least four.

## A universal bill

Suppose $m-2$ names suffice for the first three layers, padding with other names of the cover. Enlarge to maximality within the full cover. No color is a star, by minimality. The required incidence total is
$$
 T=\binom m5+12\binom m4+45\binom m3.
$$
Above size $K=3\binom{m+3}3+\binom{m+3}2$, choose a maximum-degree point as center. There are at most $m+2$ exceptions by [the diversity theorem](heavy.md#two-four-sets-suffice-above-triangle-size).

For a marked center with one exception, the exception consists of the other five marks by [repair](repair.md#one-exception). This permits at most $5\binom m3$ incidences on the counted layers. Otherwise take two exceptions of ordinary sizes $a,b$, with $x$ ordinary and $y$ marked points in common. Put
$$
 D(a,b)=\binom{m-a}4+b\binom{m-a}3.
$$
The class supplies at most
$$
 D(0,5)-D(a,a)-D(b,b)+D(a+b-x,a+b+y-5)+m+2.
$$
Indeed subtract center sites avoiding either exception, adding back the common avoidance count. There are $a+b+y-5$ other marks outside the union. Maximize over the feasible parameters and take the maximum also with $K$ and the single-exception bound. Call the result $M$.

For a large ordinary-centered class with one exception of ordinary size $a$, a bound is
$$
 1+\sum_{i=0}^2\left[\binom6i\binom{m-1}{4-i}
 -\binom{1+a}i\binom{m-1-a}{4-i}\right].
$$
With two or more exceptions, inclusion-exclusion even on all layers gives
$U=\binom{m+5}4-2\binom m4+\binom{m-1}4+m+2$.
Take $O$ to be the maximum of the single-exception bounds, $U$ and $M$.

## Restricting the same names

[Integer check](lower_six.py) gives
$$
 T>(m-11)O+9M\qquad(11\le m\le20).
$$
The smallest gap is 618. Thus at least $m-10$ of the selected colors are large with ordinary centers. Delete the centers of that many, padding to exactly $m-10$ ordinary deletions. For $m=10$ take none.

Eight other colors remain. On ten ordinary points any one color serves at most 600 two-mark sites. Take three disjoint uniform triples by permuting the points and pair them with a uniform ordered perfect matching on the marks. The three sites are disjoint and each is individually uniform among 1800 possibilities. The selected center classes together supply at most $(m-10)(m+2)\le220$ exceptions. This is short of demand since $4800+220<5400$.

This argument does not exclude four remaining colors. In that case nine other classes, rather than eight, can survive at ten points and their elementary capacity already equals the demand.

## Four residual names are impossible too

In fact **at least $m$ distinct colors occur on the first three layers in every trimming**. This extends the order-27 lower-layer conclusion to every remaining order with six units. Consequently degree-three extraction always recovers the entire coloring in this branch. This does not exclude a cover whose record decodes completely.

Suppose $m-1$ colors suffice on those layers. Work with their maximal enlargements in the original cover as before. At most one marked HM color occurs, by [the bound on centers](paid-block.md#theorem) and [nonrepetition](Fourteen-Columns.md#a-witness-outside-the-ordinary-restriction). Call a class large above $K$, with one fixed maximum-degree center. Write $j$ for the number of large ordinary-centered classes among the selected colors and $r$ for the number among those $j$ having at least two exceptions.

### A sharp alternative at eleven ordinary points

On any eleven retained ordinary points consider one original maximal class. Write $t$ for its number of uses on sites with precisely two of the six marks. Its bill is at most 825. More strongly,

* unless it is marked HM, $t\le735$,
* if it has two distinct ordinary members on this restriction, $t\le675$.

For each marked pair take its family of ordinary triples. Sum their sizes over a perfect matching of the six marks. If at least two families are nonempty, the sum is at most 135. Indeed in decreasing size order $a\ge b\ge c$, $b>0$, the complements of the middle family are $b$ eight-sets. Their triple shadow excludes members of the largest family, so $b\le a\le165-s(b)$ with $s$ the Kruskal–Katona bound. The [checker](four_remainder.py) verifies $165-s(b)+2b\le135$ for all feasible $b$. If just one family is nonempty it has size at most 165, or 135 in the presence of two ordinary members since their six-point complements together contain at least $40-10=30$ triples. Each pair occurs in three of the fifteen matchings. This proves the second assertion and the general bound.

If $t>735$, at least seven matchings have sum above 135, since $15\cdot135+6\cdot30=3\cdot735$. Thus at least three distinct pairs have size above 135. Every positive pair meets each of these, since a disjoint positive pair would force avoidance of at least $\binom83=56$ triples. The large pairs cannot form a triangle, which would confine all uses to three pairs. They therefore contain a three-edge star and every positive pair contains its center $i$. An original exception missing $i$ with $h\le4$ marks forbids at least
$$
 (5-h)\binom{6+h}3\ge100
$$
of the 825 sites through $i$, even if some exception points were deleted. Hence only the other five marks can be an exception. Nonstar status and maximality now force marked HM.

### The price before restriction

Run `python3 four_remainder.py`. Prices are in hundredths. Give ordinary sites weight $w/100$ and all other counted sites weight one. For $m=11,\ldots,15$ use $w=100$, then $82,84,87,88,90$ respectively through 20. Write $T'$ for weighted demand in hundredths.

The script computes the ordinary HM bound $H$ as above with these weights. For a large ordinary-centered class with at least two exceptions use the analogous weighted two-exception bound $U'$ in hundredths. Explicitly the through-center contribution avoiding $a$ ordinary points and all but $b$ marks is
$$
 O(a,b)=\sum_{i=0}^2 w_i\binom bi\binom{m-1-a}{4-i},\qquad (w_0,w_1,w_2)=(w,100,100).
$$
Use $O(0,6)-O(a,1+a)-O(b,1+b)+O(a+b-x,a+b+y-4)$ plus $100(m+2)$ for exceptions, with the previous intersection notation. Take the maximum.

In whole units let $G$ bound the marked two-exception price and $L$ the same price when the chosen pair does not share four ordinary points. Include $K$ in both. For $L$ include also the case of three exceptions in a six-set with distinct omissions. If the union has $i$ ordinary points and $a$ omissions are ordinary, the bound is
$$
 D(0,5)-aD(i-1,i-1)-(3-a)D(i,i)+2D(i,i-1)+m+2.
$$
This is inclusion-exclusion. If every pair shares four ordinary points but there is no common ordinary four-set, a third exception missing one point of the first intersection contains both remaining points of the first union, giving this six-set case.

Only four premiums $G-L$ need be allowed. Indeed [unit columns](unit-columns.md#result) permits at most two marked centers having a common ordinary four-set of exceptions. At each such center charge the first two classes in full. A further class has at least $64(m-12)$ one-mark sites already covered twice, when $G>L$ (then $m\ge16$). These are rows meeting all three ordinary four-sets, since all pairs from the center to its trace are forced. The count is minimized for disjoint traces. To separate an overlap replace a shared point in one trace by a fresh point. Every newly hitting row must contain the fresh point and miss the shared one. Swapping them injects these rows into those lost. For disjoint traces just count one point per trace and one outside. The checker verifies this pays the premium. Clipping at demand makes the discounts simultaneous by processing classes in order.

Thus a necessary inequality is
$$
 T'\le(j-r)H+rU'+100\left((m-1-j)L+4(G-L)+(5\binom m3-L)_+\right).
$$
The last term allows the unique possible marked HM. The checker verifies $H>U'$ and $H\ge100G$, and strict failure at $(j,r)=(m-12,0),(m-11,2),(m-10,4)$, skipping the first when negative. The smallest strict gap is 12160 hundredths. Hence $j\ge m-11$, with $r\le1$ at equality and $r\le3$ one step higher.

### Closing the three cases

Delete the indicated ordinary centers, padding to the stated number of points. Each selected HM supplies at most one surviving membership and each other selected class at most $m+2$.

* If $j\ge m-9$, delete $m-9$ centers. On nine ordinary points eight colors supply at most $8\cdot420$ two-mark memberships by three disjoint sites. The gap of 420 exceeds $(m-9)(m+2)$.
* If $j=m-10$, delete all $j$. This is also the direct argument for $m=10$, with no deletions regardless of $j$. Fewer than 100 memberships survive from deleted colors. Two of the remaining nine must have ordinary members, since $252-99>126$. Each such class supplies at most 550 two-mark uses by [the ten-point shadow bound](Common-Realization.md#restriction-and-shared-cost), the others at most 600. The resulting gap is at least 100.
* If $j=m-11$, delete all $j$. At most 30 memberships survive. Among the remaining ten some class has at least two ordinary members since $\binom{11}5=462$. Thus the two-mark supply is at most $825+8\cdot735+675+30=7410$, short of $45\binom{11}3=7425$.

This proves the assertion through order 26. Use the existing order-27 argument for the endpoint.

## Every four names cost at least 47 on the lower layers

Use maximal classes. Delete **any** four names and compute actual deficits on sites with zero, one or two marks, allowing every surviving membership. Their sum is at least 47. This includes the preferred order-27 case. No assertion of sharpness is needed.

Suppose there are at most 46 losses. These cost at most 4600 hundredths in the price check. All three strict comparisons survive. The removed ordinary centers in the restriction argument may coincide, since deleting extra ordinary points cannot create a new use. Here are the sharper final bills.

At eleven the non-HM bound improves to **725**. If $t>725$ at least two pairs have size above 135, since just one permits at most $3\cdot165+12\cdot135=2115$ over the matchings. The two pairs must meet. For pairs $ia,ib$ the only possible positive pair outside the star at $i$ is $ab$. If its size $b'$ exceeds 135 the triangle argument applies. If $1\le b'\le135$, the other three star pairs have size at most $165-s(b')$ each, so the total is at most $330+328$ by the shadow calculation in the checker. If $ab$ is absent use the same original exception test as before. With $30+46$ losses allowed there must still be a class serving two ordinary sites, and
$$825+8(725)+675+30+46<7425.$$

At ten, nine classes require at least **120** losses in total. Otherwise at least $252-119=133$ ordinary sites are covered. If three classes have ordinary members the bound 550 costs at least 150 two-mark uses. Otherwise both ordinary contributors supply at least seven sites each by the complementary-pair bound of 126. Already two distinct ordinary members force two-mark capacity at most 540. Indeed their five-point complements together contain at least $20-4=16$ triples. In the perfect matching argument one nonempty family then has size at most 104, and two or more give at most 108 by the shadow check. Thus $2(600-540)=120$ losses are necessary. But deletion of the centers costs at most 73, and $73+46<120$. At nine the gap of 420 exceeds $242+46$.

For the [preferred endpoint](Common-Realization.md#twenty-colors-cannot-carry-the-lower-layers-at-27), both price gaps exceed 46 and the two restriction comparisons use $276+46<420$ and $55+46<120$ respectively. These checks are included in the same replay.

In particular choose any three names $D$ and any further name $c$. If the actual lower-layer deficit after dropping $D$ is $h$, at least $47-h$ lower sites using $c$ are at or below demand after dropping $D$. Each such site can lose only one further incidence on removing $c$. If some three names are completely inactive on these layers, every other color therefore has at least 47 tight lower sites. This is a constraint on a completely decoded record. It does not rule out all such records.
