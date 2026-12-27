# Ninety misses from the two active conditions

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Partially color the five-sets of twelve points with three colors,
different on disjoint sets. At a miss $C$ label each pair of its
seven exterior points by the color of the other five exterior
points, leaving a blank at another miss. Call $C$ active when
some triangle has three different labels.

Assume the following only at active misses.

1. Each $C+t$ has exactly one color $a_C(t)$ among its colored
   facets. Every pair $ij$ with $a_C(i)\ne a_C(j)$ is labeled.
2. For each $x\in C$, all exterior $t$ for which $C-x+t$ is
   missed have the same $a_C(t)$ if there are any.

**At least 90 sites are missed.** There are no assumptions of
privacy, closure, general six-set coverage or an inactive degree
bound. The [three-block example](Active-Ninety.md#the-sharp-bound)
gives equality.

Assume at most 89 misses. By the
[crossing theorem](Opposite-Fives.md#the-last-profile)
every active miss is terminal. Its exterior classes $P_i$,
in decreasing order of sizes $s_i$, are all nonempty.
Its five points partition into groups $U_i$ of sizes $c_i$,
where deleting a point of $U_i$ gives exactly $P_i$ as missed
replacements. Each $c_i\le4$ since $C+t$ has a colored facet.

## The accounting units

Use the [singleton reduction](Singleton-Transfers.md#keeping-active-rows-in-the-matching)
with [simultaneous active erasure](Active-Erasure.md#the-rule).
The units throughout are $1/600$ of the charge in that reduction.
Each miss gets an allowance of $6086$ beyond its basic mark cost.
**The sum of charges above the allowances must be at least 146.**
We will show it is at most zero.

Use the [product of active swaps](Full-Factor.md#the-product)
for each component $J$ of active misses under single exchanges.
With disjoint blocks $S_i$ of sizes $s_i+b_i$ and remaining
points $R$, its sites are exactly
$$
                  C=R\cup Y_1\cup Y_2\cup Y_3,
           \qquad Y_i\in F_i\subseteq\binom{S_i}{b_i}.
$$
Here $P_i=S_i-Y_i$. Each $F_i$ is connected under exchanges
and has empty intersection. By the [shadow argument](Swap-Shadows.md#proof)
$Y_i\subseteq U_i$, so $b_i\le c_i$. Let $l_i(C)$ count
active exchanges in color $i$, the degree of $Y_i$ in $F_i$.
For a singleton exterior class, $F_i$ consists of all choices
since it has empty intersection. Hence $l_i=b_i$ in that case.

Type $511$ already pays for itself by the ten same-class
omissions in [active erasure](Active-Erasure.md#the-rule).
Type $322$ is excluded below. For types $421$ and $331$,
the [active savings](Active-Erasure.md#savings-on-a-component)
give the following upper bounds on the excess per active miss.
$$
 \begin{array}{c|l}
  421 & 2674-240\binom{c_2}{2}-960c_3-1080l_2-2160l_3\\
  331 & 6514-180\left(\binom{c_1}{3}+\binom{c_2}{3}\right)
                 -1080(c_3+l_3)-360(l_1+l_2).
 \end{array}                                                     \tag{1}
$$
For $331$ we may interchange the first two colors to take
$b_1\ge b_2$.

## Paying by four-faces

An inactive miss $E$ is ordinary here if no complement of $E+y$
is tricolored. It saves at least 734 units in this case,
and at least zero otherwise. The following rule permits
using these savings on **different components at once**.

A component owns the following four-sets.

* The four-subsets of its active members.
* The sets $B$ outside one of its members $C$ and a transversal
  of the three exterior classes at $C$.

The second kind have extensions $B+t_i$ of all three colors,
whereas the first kind have exactly two colors on their
extensions by terminality. No four-set is owned by two
components. For the first kind this follows by adjacency.
For the second kind every choice of three extending points,
one per color, gives an active complementary five-set by
the definition of activity. All choices are connected by
changing one representative at a time.

Allow **135 units per owned face** of an ordinary inactive
miss. Additionally, an inactive singleton exchange $E=C-x+t$
in type $421$ or $331$ pays respectively 1800 or 1356 units
to the component of $C$, once per distinct $E$. This is the
[extra singleton saving](Singleton-Transfers.md#an-inactive-singleton-exchange),
beyond the ordinary 734 units. Such an $E$ has the distinguished
vertex $x$ of full labeled degree and all pairs between the
two other groups blank. It identifies the component uniquely.
Indeed with $E,x$ fixed, different choices of $t$ give adjacent
active members.

### Components with only singleton swaps

For type $331$ with $b_1=b_2=0$, use the following higher rate
**in place of** the ordinary rate. For every $x\in R$ whose
list is in a nonsingleton class, each exchange $E=C-x+t$
to that class pays **$845/2$ units**, even if $E$ is not
ordinary. Charge the face $E-t=C-x$. No other active member
extends that face since $x$ is fixed. At a given $E$ all
such charges also have distinct $x$. Otherwise there would
be a swap to a nonsingleton class, since $E-t+x$ and
$E-t'+x$ differ by such a swap.

To verify the simultaneous rates, write $L(v)$ for the
incident label set of a vertex of the exterior graph of $E$.
Each charged $x$ satisfies these conditions for colors $i,j$.

* $L(x)=\{i,j\}$.
* There are disjoint groups of sizes three and one outside
  $x$, with all pairs between them blank. In one group the
  edges to $x$ have label $i$ and incident labels avoid $j$.
  In the other the roles are reversed.

Indeed these are the two exterior classes other than that of
$t$. The labels at $x$ come from the exterior pairs involving
$t$ at $C$, and avoidance follows by the colored exchanges
at $C-x$. The blanks follow from the
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
since $E$ is inactive.

A singleton payment above cannot coexist with a higher-rate
charge at the same $E$. Its unique full-degree vertex cannot
be the center of a different charge, by adjacency, or be
in either group of a different center, by the required blanks.
Any other vertex has at most three labeled neighbors apart
from the full-degree vertex, since the larger group in that
singleton calculation has size at most four.

For an inactive row let $d$ be the charge in units above the
basic mark cost from [line four](Separated-Stars.md#the-five-row-bounds).
When $n$ distinct vertices satisfy the two displayed conditions,
$0\le n\le5$, the [row calculation](owner_rows.cpp) gives
$$
        2(6086-d)\ge845n+270(5-n)[E\text{ ordinary}].           \tag{2}
$$
The code uses the same enumeration and charge as
[the tricolor rows](Tricolor-Price.md#averaging-and-the-row-calculation).
For each potential center and label order, try the point in
the group of size one and count the possible points of the
other group joined to it by blanks. All allowed values up to
the number of centers and five are checked. The last column
is the minimum difference of the two sides of (2).

| $n$ | Rows | Minimum |
|---:|---:|---:|
| 0 | 20,343,979 | 0 |
| 1 | 316,412 | 575 |
| 2 | 16,243 | 0 |
| 3 | 575 | 1513 |
| 4 | 45 | 1250 |
| 5 | 0 | |

This proves the payment rules.

For a component of this kind write $b=b_3$, $L=b+1$ and
$u=c_3-b$. These are constant throughout the component.
In fact under a swap $y\to t$ of color $i$, membership in
$U_i$ of any fixed point $x\in R$ is preserved, since
$$
             (C-y+t)-x+y=C-x+t.
$$
There are $u$ distinct singleton exchanges to inactive misses,
one per such fixed point, since the result includes all of
$S_3$. The other $5-b-u$ fixed points at each of the $L$
members supply three higher-rate charges each. Thus the net
excess using (1) is at most
$$
 L\big(6514-2160b-1080u-180[b=u=0]\big)
      -1356u-\tfrac{845}{2}\,3L(5-b-u).
$$
At $b=u=0$ we used $c_1+c_2=5$. This expression decreases
in $u$ for $0\le b\le4$ and is negative at $u=0$ for all
five choices of $b$.

For an isolated $421$ member the singleton payment and (1)
suffice when $c_3>0$. Otherwise the
[two extra layers](Isolated-Terminals.md#two-extra-layers)
give at least $2+6c_1+2c_2$ ordinary inactive misses among
its two forced families, each with an owned face. Thus
$135(2+6c_1+2c_2)\ge2674-240\binom{c_2}2$ for $c_1+c_2=5$,
$1\le c_2\le4$.

## A reversal using the true singleton swaps

There is one further saving for type $331$ when $b_2=0$
and $b_3=1,2$. It subtracts respectively **216 and 864**
from (1) at each active member, in the sum over its component.

Start with a retained member $C$ omitting $i\in P_1$ and the
singleton $t\in P_3$. Let $d$ count the points $x\in Y_3$
paired to points $q\in P_2$. When $d>0$, reverse the bit
choice at $C$ and mark its colored direct opposite. Allow
one flag there. This replaces three possible list disagreements
by two, plus the opposite mark and $4/5$ for the flag. The
cost increase is at most $4/5$ in the original units. No
erasure at $C$ was counted since $x\notin U_2$. No
disagreement here had a true-swap discount since $b_2=0$.

For each of those $d$ pairs the active $C'=C-x+t$ omits
$x,q$ of classes $3,2$. Its disagreement at $i$ is covered
by the new direct mark, which is one of its two columns.
Indeed with $B$ outside $C+i+t+q$ this mark is $B+q$.
The covered disagreement is distinct for each specified
pair and source. Given $C'$ and its disagreement at $i$,
the matching recovers $t$ as the partner of $i$ and $x$ is
the omitted singleton. The exchange from $C'$ deleting $t$
and adding $i$ is not a true swap, so this was not an earlier
discount. Neither $C$ nor $C'$ is erased. This modification
also respects the [erasure proof](Active-Erasure.md#checking-the-tables),
which only tests unmarked rows against one another.

For each of the three omitted pairs the expected net saving
is $\mathbb E d-\tfrac45\Pr(d>0)$ with the other five points
paired uniformly. Here $\mathbb E d=3b_3/5$ and
$\Pr(d=0)=\binom{2}{b_3}/\binom5{b_3}$. Multiplication by
$3\cdot600$ gives the claimed integers.

## The remaining components

It remains to consider components with $b_1+b_2>0$.
The [component certificate](Component-Certificate.md#the-claim)
shows that each such component of type $421$ or $331$
pays its entire excess from its own faces and singleton
exchanges. It uses (1) with the last reversal and the
single active layer theorem. This part is an integer
calculation with products of connected families.

## Excluding type 322

A [nontrivial component](Terminal-322.md#the-colored-exchanges-finish-every-nontrivial-component)
is impossible. For an isolated member repeat the
[isolated case](Terminal-322.md#the-isolated-case) on the
original twelve points with two changes. Delete all 924
clauses requiring six-sets to be nonblank. At **active**
sites only, require every extension palette to be nonempty,
all three colors to occur among these palettes, and every
deletion to have some missed replacement. These are necessary
by the active conditions and terminality. The
[generator](isolated_322_exact.py) fixes the exterior classes
in sizes $3,2,2$, branches on the three row counts and requires
the same inactive extensions at all transversals and full
lists as before. With at most 89 misses the resulting formula
has 30,036 variables and 448,207 clauses. CaDiCaL 2.1.2 and
the independent [ordered RUP checker](square_rup.cpp) give
434,071 verified inferences proving unsatisfiability.

Thus all types are accounted for, contradicting the required
positive excess. The row and isolated calculations replay as
follows, with assertions enabled.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -march=native owner_rows.cpp -o /tmp/owner_rows
leancap-run /tmp/owner_rows
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B isolated_322_exact.py --checker /tmp/square_rup
~~~
