# Ninety with an independent moving color at mixed components

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

Partially color the five-sets on twelve points with three
colors, different on disjoint sets. Assume the
[exterior hypothesis](Effective-Links.md#a-list-theorem-without-a-swap-condition)
at each active miss. Use effective exchanges to form
components on the active misses. A component is mixed if
an exterior color changes at a common exterior point
across some exchange.

At each mixed component $J$ put $R=\bigcap_{C\in J} C$.
Allow any of these alternatives, separately at each $J$.

1. The members have four common points.
2. Some color varies independently, in the following
   sense. No change at a common exterior point enters or
   leaves this color, and its exterior class varies in
   $J$. Write $S$ for the union of these classes.
   Each member contains at most one point outside $S\cup R$.
3. Some color varies independently as in 2 and its
   exterior class is a singleton with at least three
   choices. The rest of the component is unrestricted.

**There are at least 90 misses.** No common point is
required in alternatives 2 and 3. There is no condition
on components without exterior color changes.

We give a numerical extension of the theorem at the end.
Assume for contradiction there are at most 89 misses.

## Charges on singleton choices

By [the product assertion](Separated-Factor.md#independent-exchanges)
the varying exterior class in 2 or 3 moves independently
of the other two. In case 2 it must be a singleton by
[the separated factor bound](Separated-Factor.md#result).
Write $S$ for its support and $b=|S|-1$. Each fixed choice
of the other two classes occurs with every singleton
from $S$.

Use the [matching accounting](Shared-Columns.md#a-saving-at-a-common-split)
in units of $1/600$. On each such slice of the component
use only the preserving swaps in the singleton. The
following are upper charges per member, averaged over the
slice.

| Type | $b=1$ | $b\ge2$ |
|---|---:|---:|
| $511$ | $-3086$ | $-3086$ |
| $421$ | $-1886$ | $-3566$ |
| $331$ | $1978$ | $-1766$ |

The first line uses only the same-class erasures. In
the second use the [singleton savings](Positive-Packing.md#which-components-need-a-separate-charge)
$3120b$ against the initial 2674. When $b=1$ also use
the sharing saving 1440. The pair and four-class are
fixed within the slice, and we take no other swap
discounts there. In particular the two disagreements
whose columns are shared were charged in full before
sharing. The last line is the [two-triple table](Shared-Columns.md#two-triples-and-a-singleton)
with the first triple also fixed. These estimates use
true singleton swaps, and allow further exchanges outside
the slice. Indeed each group sharing a column stays in
the slice, and each cross erasure uses the actual
singleton swap. Same-class erasures and the endpoint
checks for blank columns hold throughout the component.

This gives a saving of at least 1766 per member when
$b\ge2$. We will prove a saving of at least 1496 on
average also for $b=1$ in alternative 2.

## Splitting a five-set into a pair and a triple

Take alternative 2 with $b=1$. As in
[the one-point description](Separated-Factor.md#one-remaining-point)
use colors 1 and 2 on the moving graph $Z$ and color 3
for the singleton. Here $T=S\cup R$ has size five, with
$|S|=2$, $|R|=3$, and $W$ is the complementary seven-set.
The members are
$$
                        (T-u)+t,\quad u\in S,\ t\in Z.
$$
Write $n=|Z|$. The exterior classes at $t$ are $P_t,Q_t$
and $\{u\}$. There are $a,c$ points in the first two
classes outside $Z$, respectively, with $a\ge c$ and
$n+a+c=7$. Use
$$
     \Lambda=\{W\setminus\{t,x,y\}:t\in Z,\ x\in P_t,\ y\in Q_t\}.
$$
The [mandatory count](Separated-Factor.md#one-remaining-point)
is
$$
                 m=2n+3|\Lambda|+ac .
$$
These misses use four, one or zero points of $T$,
respectively. Each $L+u$ for $L\in\Lambda$, $u\in S$
has color 3.

Give each pair $p=\{t,x\}$ in $W$ meeting $Z$ the color
of $x$ at $t\in Z$. Symmetry makes this well-defined.
Choose a pair $Y\subset T$ with one point in $S$ and
one in $R$. Consider the following sites.
$$
    X_p=(T\setminus Y)\cup p,\qquad
    E_L=Y\cup(W\setminus L),\quad L\in\Lambda .
$$
If colored, $X_p$ has the prescribed pair color, being
a facet of the extension by $x$ of $(T-u)+t$ for
$u\in Y\cap S$. Also $E_L$ cannot have color 3 by
$L+u'$ for $u'\in S-Y$. Each $p\subset L$ gives a
disjoint $X_p$. Consequently, **either $E_L$ is missed
or the surviving pairs in $L$ use at most one color**.

Let $q$ be the least number of deletions of pairs and
four-sets making each undeleted four-set contain pairs
of at most one color. Each $Y$ costs at least $q$ new
misses. Indeed the sites $X_p,E_L$ use three and two
points of $T$, respectively, and determine $Y$. Hence
$$
                          m+6q\le89 .
$$

## Four small tests

Use [singleton_factor.py](singleton_factor.py). Enumerate
the binary graphs as in
[the finite reductions](Separated-Factor.md#finite-reductions)
with $s=b=1$, $f=2$, $\ell=1$, $g=0$. For $q$, record
at each $L$ the two masks of its present pairs of colors
1 and 2. Discard entries with an empty mask. Pick any
remaining entry and branch on deleting the entry,
deleting its entire first mask or deleting its entire
second mask. Pair deletions remove these bits in every
remaining entry. The three branches cover every solution,
and deleting all pairs gives the initial upper bound.

| $n$ | $m\le89$ | $m+6q\le89$ |
|---:|---:|---:|
| 3 | 4 | 3 |
| 4 | 14 | 6 |
| 5 | 37 | 6 |
| 6 | 99 | 1 |
| 7 | 73 | 0 |

Apply the first column of the charge table, summing one
copy per $t\in Z$. This sum is half the component charge.
Exactly four shapes still have sum above $-1496n$.
Use 0 for color 1 and 1 for color 2 in lexicographic
pair order.

| $n$ | $a$ | Word | $m$ | $q$ | Sum |
|---:|---:|---|---:|---:|---:|
| 3 | 3 | 110 | 60 | 4 | $-1794$ |
| 4 | 3 | 111110 | 59 | 4 | 184 |
| 4 | 3 | 111100 | 53 | 2 | $-4880$ |
| 5 | 2 | 1101110000 | 64 | 4 | $-4102$ |

Use the [coloring and activity test](Separated-Factor.md#the-six-tests)
with the $m$ forced misses, the prescribed colors from
all representative triples and the same symmetry rule.
The first seven points are $W$, the next two $S$. At
each $X_p$ require a miss or its pair color. These clauses
follow from the prescribed colors, so the previous
symmetry comparisons still apply. Indeed at each member
the prescribed cross labels give the full two incident
colors at every vertex, determining its exterior assignment.

For the budget take the six disjoint groups of sites
$X_p,E_L$. Count the misses in each group in unary,
discard the first $q$ outputs and bound the combined
remaining counts and all other unprescribed misses by
$89-m-6q$. This is valid since every group has at least
$q$ misses. For a count bound $h$ it suffices to retain
outputs through $q+h+1$, as larger counts already exceed
the bound.

Replay with CaDiCaL and [the ordered RUP checker](square_rup.cpp).

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B singleton_factor.py --checker /tmp/square_rup
~~~

| Word | Variables | Clauses | Verified inferences |
|---|---:|---:|---:|
| 110 | 7702 | 63729 | 4132 |
| 111110 | 8027 | 64110 | 7068 |
| 111100 | 9529 | 76149 | 114479 |
| 1101110000 | 6652 | 59996 | 2370 |

All four tests give contradictions. Thus all components
added in alternatives 2 and 3 save at least 1496 per
member on average.

## Combining components

Use the [mixed link proof](Mixed-Links.md#the-theorem)
with these additional components. Here are the details
of the transfer.

* At regular components use the [one-way opposite test](Universal-Opposite.md#result).
  This dispenses with all restrictions on the components
  of forced opposite misses.
* In the [root payments](Mixed-Links.md#payments-at-a-root)
  and the subsequent [positive packing](Positive-Packing.md#the-theorem)
  the additional components meet the required saving of
  734 for any subset of their members by the average
  bound on the whole component. The placement checks on
  the charged list and the exceptions are unchanged.
  The same applies in the [adjacent H argument](Effective-Swaps.md#two-adjacent-h-components).
* In the [remaining crossings](Mixed-Links.md#the-remaining-crossings)
  the source components are still regular. At a crossing
  the receiving members belong to a single component by
  changing their representatives one at a time at the
  common opposite four-set. The source estimates use the
  survivor counts at that four-set. The
  [capacity bound](Active-Row-Closure.md#capacity-of-the-other-components)
  limits all bills to 1496 per member. This bound uses
  just the source counts and distinctness of the
  four-faces sending bills. It needs no preservation in
  the receiving component. Thus the new components pay
  their full bills. All other receivers retain the
  bounds of the mixed link proof.

The resulting nonpositive total charge contradicts the
required 146, proving the theorem.

In fact this argument allows **any additional mixed
components with compatible matching savings averaging
at least 1496 per member**. For instance one may also
allow two choices of an independently varying singleton
with arbitrarily many remaining moving points if the
numbers $p,q,r$ of members of types $511,421,331$ satisfy
$$
                        1590p+390q\ge3474r .
$$
This is exactly the first charge column after reserving
1496 per member.
