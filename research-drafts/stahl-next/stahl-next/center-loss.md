# Charging a surplus center to the losses through it

## Theorem

A strict improvement below 27 reduces to **at most three mark units**.
More precisely, take a palette attaining the least loss among the
allowed smaller orders and weights, breaking ties by least order and
then least mass. Assume its loss $D$ is at most 26. We allow the
weights to be required to fit below a given input under an injection,
as in the [leading coefficient problem](radius-core.md#residue-three).
Use base demand one. By the preceding results we have
$$
 6\le D,\qquad 12\le n\le17 .
$$
Here the lower bound is the [five-loss theorem](four.md#theorem).
Orders through [eleven](two-eleven.md#theorem) are settled, and
[seventeen suffices](neighborhood-price.md#result). The previous
weight bounds leave only order twelve for mass five and orders
twelve and thirteen for mass four. No color lies in a star. Enlarge
all colors to maximal intersecting families.

Write $h_x$ for the number of Hilton–Milner classes at $x$. At the
end of the reduction we also have
$$
 h_x\le e_x\quad(e_x>0),\qquad h_x\le1\quad(e_x=0).
$$

## A forced loss at each neighbor

Let $P(S)$ denote the set of colors at $S$, and $D_x$ the sum of the
losses through $x$. Take a Hilton–Milner class $F$ at $x$ with
exception $E$. Then
$$
 |P(E)|\le1+e(E),\qquad
 P(E-v+x)\subseteq P(E)\quad(v\in E).
$$
The first inequality follows by replacing $F$ by a full star if its
exception is already paid without it. For the second use
[ordered repair](repair.md#one-exception) with losses. If another
color at $E-v+x$ lacks $E$, all its members missing $x$ meet $E$.
Add $E$ to it and drop its members disjoint from $E$. These all
contain $x$ and were absent from $F$. Filling $F$ to the star
compensates every deletion. The resulting star can be stripped,
contradicting minimality. The reasoning applies even when $x$ has
no mark.

Consequently each of these four neighbors of $E$ has deficit at
least $(e_x-e_v)_+$. On the other hand, if $h_x\ge e_x+1$, drop
exactly $e_x+1$ of those classes and restrict away from $x$. The loss would be
at most $D-D_x+e_x+1$, and the number of remaining colors is the
required one for the smaller problem. Therefore
$$
 \boxed{\quad h_x\ge e_x+1\quad\Longrightarrow\quad
 5e_x-W\ \le\sum_{v\in E}(e_x-e_v)_+\ \le D_x\le e_x .\quad}
$$
This holds for each exception at the center, without adding bounds
for overlapping neighbors. In particular $4e_x\le W$ there. When
$W\le3$, no marked point can be such a center. At every ordinary
center all losses avoid the center.

## One extra color

For $W\le4$ we also have $h_x\le e_x+1$. Suppose $h_x\ge e_x+2$.
The preceding inequality leaves $e_x=0$ or $W=4,e_x=1$. In the
latter case it gives $D_x\ge1$. Drop exactly $e_x+2$ classes and
$x$. The resulting loss is at most $D+2$ and we can add one
arbitrary color. Only loss exactly $D+2$ could cause trouble,
since a single missing membership is easily filled.

If two different deficient sets meet, assign the new color to
both. If the deficient sets are pairwise disjoint their total
demand is at most $\lfloor(n-1)/4\rfloor+W-e_x$. This is at most
seven, since mass four requires $n\le13$. But $D+2\ge8$.
Thus we could always reduce the order, as required.

## Restricting the other classes

On $m>8$ points use the [Hilton–Milner and Han–Kohayakawa
bounds](../stahl-four/structural.tex) for diversity at least one
and at least two respectively,
$$
 M_m=\binom{m-1}3-\binom{m-5}3+1,\qquad
 K_m=3\binom{m-3}2+m-3 .
$$
In a maximal nonstar a single exception gives the full Hilton–Milner
family, so all other families have diversity at least two. These two
bounds persist **separately** under restriction by the [diversity
lemma](nonstar-ten.md#restriction-while-preserving-diversity). An
ordinary Hilton–Milner center can be removed with its class at cost
at most one. When $W\le4$ we can do this at any number of ordinary
centers since they are distinct.

## Five units

At order twelve ten classes must supply at least
$\binom{12}4+5\binom{11}3-26=1294$. As $M_{12}=131$ and
$K_{12}=117$, at least nine are Hilton–Milner. Replace **any eight**
by their stars, incurring at most 34 losses in total. Write $x_i$
for the number of selected centers there minus $e_i$, so $\sum x_i=3$.
The other two classes face demand $(1-x(S))_+$. The eight smallest
entries have nonnegative sum. Otherwise each of the 35 complementary
pairs there incurs at least one loss. In increasing order $x_9$
cannot be negative, and if positive the last four entries sum to
at least four. Thus $x_9=0$ and no entry is negative.

Writing $h=\sum h_i$, every marked point therefore has
$h_i\ge e_i+h-8$, by omitting up to $h-8$ of its classes. Since
$h\ge9$, the forced-loss inequality gives $e_i=1$ at every mark.
But then $h\ge5+5(h-8)$, impossible for integral $h\ge9$.

## Four units

If $h_x>e_x$ at a marked point, then $e_x=1$ and $D_x\le1$.
Each exception at $x$ must contain at least three other marked
points, so the four marks are all units. There are exactly two
classes at $x$. For two such repeated marked centers $x,y$, all four
of their classes contain every set through $x,y$. On a set with
just these two marks the demand is three, wasting at least one
membership.

Remove ordinary centers with their classes down to nine points
or until none are left. At nine the loss would be at most
$26+13-9=30$, but six classes there supply at most $6\cdot53=318$
of 350 demanded memberships. Thus we stop at $10\le m\le13$,
with all remaining Hilton–Milner centers marked. Let $j$ count
these classes. They and the other $m-3-j$ classes are allowed at
most $39-m$ losses. Hence the available waste is at most
$$
 B_m(j)=jM_m+(m-3-j)K_m-\binom m4-4\binom{m-1}3+39-m .
$$
At least $j-4$ marked centers are repeated if $j>4$. Count forced
waste on the sets with exactly two repeated marks. Different pairs
charge different sets, so for $j\ge6$ this costs at least
$\binom{j-4}2\binom{m-4}2$.

| $m$ | $B_m(5)$ | $B_m(6)$ | $M_m-K_m$ | Cost of the first repeated pair |
|---|---|---|---|---|
| 10 | −2 | 3 | 5 | 15 |
| 11 | −1 | 8 | 9 | 21 |
| 12 | −5 | 9 | 14 | 28 |
| 13 | −19 | 1 | 20 | 36 |

The available waste is negative through $j=5$, insufficient at six,
and increases more slowly than the required waste thereafter. This
proves the theorem.
