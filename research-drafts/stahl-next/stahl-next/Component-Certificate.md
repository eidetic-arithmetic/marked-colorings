# Accounting on products of active exchanges

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The claim

Continue the proof of [ninety from the two active conditions](Terminal-Accounting.md#the-theorem),
so there are at most 89 misses and no crossing. Fix an active
component of type $421$ or $331$ with $b_1+b_2>0$, in the
notation of [the accounting units](Terminal-Accounting.md#the-accounting-units).
For type $331$ take $b_1\ge b_2$. Charge (1) there, including
[the additional reversal](Terminal-Accounting.md#a-reversal-using-the-true-singleton-swaps)
for $331$ when $b_2=0$ and $b_3=1,2$.

**The component's total charge is at most its payments.**
These comprise 1800 or 1356 units at its distinct inactive
singleton exchanges for $421$ or $331$, respectively, and 135
per owned four-face of an ordinary inactive miss. No other
component's payments enter this calculation.

The [checker](terminal_accounting.py) implements the following
bounds. We spell out the reductions so that the finite checks
involve only one component at a time and a single upper bound
on the number of other misses.

## The block sizes

We may discard certain parameters immediately.

* In type $421$ we have already [paid for any singleton
  swap](Active-Erasure.md#savings-on-a-component), so $b_3=0$.
  If $b_2=4$, then $|F_2|\ge5$ and its average degree is at
  least $8/5$ by connectivity. With $c_2\ge4$ this gives
  average charge at most $2674-1440-1080\cdot8/5<0$.
* In type $331$, if $b_3\ge3$, then $c_3,l_3\ge3$ and
  $l_1+l_2\ge1$ by connectivity of a nontrivial factor.
  The charge is at most $6514-6480-360<0$.

For $0\le b_i\le4$ with $\sum b_i\le5$ apply the
[two shadows](Swap-Shadows.md#what-a-missing-swap-costs).
On one block put $s=s_i$, $b=b_i$, $n=s+b$, and let $f,d,g$
be the family size, upper shadow size and number of neighbors
outside the family. With $s=1$ their values are $b+1,1,0$.
Otherwise use $b+1\le f\le\min(89,\binom nb)$ and the following
bounds. For a nonnegative integer $m$ write $K_k^\pm(m)$ for
its binomial expansion of rank $k$ with each lower index
increased or decreased by one, respectively. Use zero for $m=0$.
Then
$$
 \begin{aligned}
 d&\ge\max\{s+b(s-1), K_s^-(f)\},\\
 g&\ge\binom ns-f-K_{s-1}^+\left(\binom n{s-1}-d\right).
 \end{aligned}
$$
The complementary $s$-sets are connected and cover all $n$
points. Each new set in a connected order can introduce at most
one point. Whenever it does, it adds at least $s-1$ lower faces.
This proves the bounds on $f$ and the first term for $d$.
The other term is Kruskal–Katona. Every $s$-set outside the
closed neighborhood has all its lower faces missing from that
shadow. The clique form of Kruskal–Katona gives the bound
on $g$. For $b\ge2$ use also the same bound with $s$ replaced
by $b$ and $d$ replaced by $K_b^-(f)$, using the original
family. Use the largest of the resulting lower bounds and zero.

Here is the function `mass` in the checker. Write $r=|R|$,
$m=\prod f_i$. Count the $m$ active sites separately. For
the inactive sites tabulate lower bounds by the counts on
$S_1,S_2,S_3,R$. Use the maximum at repeated profiles.

| First three counts | Last count | Lower bound |
|---|---:|---:|
| $b$ | $r$ | $\sum_i g_i\prod_{j\ne i} f_j$ |
| $s-\mathbf1+e_i$ | 0 | $g_i\prod_{j\ne i}d_j$ |
| $s-\mathbf1$ | 1 | $r\prod_j d_j$ |

For $r>0$ increase the combined count of profiles
$(b+e_i,r-1)$, if needed, to reach
$$
          m\min_{h}\sum_i \frac{h_i s_i}{b_i+1},
          \quad \sum h_i=r,\qquad 0\le h_i\le4-b_i .
$$
This is the [fixed-point bound](Swap-Shadows.md#components-without-a-crossing).
The minimum concerns a single active member. The resulting
bound on the **sum** is valid even if the assignments differ
between members. Use the lower bounds on $d,g$ above everywhere.
Discard totals at least 90.

For type $331$ with $b_1=4$, this leaves only $(4,0,1)$,
with seven size triples and $f_1\ge29$. This case is impossible
by [colored exchanges](Swap-Shadows.md#components-without-a-crossing).
The lower shadow of the first family contains at least 29
triples on seven points, by counting incidences. Two are
disjoint by Erdős–Ko–Rado. Take these triples, distinct
points of the second block and distinct singleton members
of $F_3$. Both sites have color 2, by deleting in block 1
and adding in block 2. Also at $(3,0,2)$ the first family
must intersect. Otherwise take disjoint members, distinct
points of block 2 and distinct singletons of the lower shadow
of $F_3$, this time deleting in block 3. Again we get disjoint
sites of color 2.

## Building the active families

Enumerate each connected family $F_i$ of the required size
and with empty intersection, up to permutations of its block.
When $b_i=0$ or $s_i=1$ the family is known. For $b_i=1$
take initial segments of singletons of length at least two.
In the remaining cases there are at most six points of the
block. For triples on six points choose neither or one member
of each complementary pair by the intersecting restriction just
proved. In the other cases take all subsets of the prescribed
size. Remove duplicates by marking all permutations. Test
connectivity by growing from one member under single exchanges.

Form the active members of their product. The function `core`
also forces the following sites.

* For each $x\in Y_i$, deleting $x$ and adding a point in
  class $j\ne i$ gives color $j$. Adding a point of class
  $i$ gives an active product member or an inactive miss,
  according to membership in $F_i$.
* For every transversal $T$ at $C$ put $B$ outside $C$ and
  $T$. Force the three colored extensions at $B$.
  For $x\in C$, $B+x$ is colored $i$ if $x$ can be exchanged
  to the representative of $i$ by an active swap. Otherwise
  $B+x$ is inactive. This is the
  [three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).

Reject any of the following conflicts, both now and after
assigning the fixed points below. A site cannot have two
colors, be both colored and missed or have the same color
as a disjoint site. A forced inactive site cannot be an
active member. There are at most 89 forced misses including
the product itself.

Each $l_i$ is known at this stage. Using the upper bound on
the charge with $c_i=b_i$, including the additional reversal
when applicable, discard nonpositive totals. Every product
that remains has at most one nontrivial factor among the
first two, as checked before `assignments`.

## Assigning the fixed points

Let $h$ be the varying index among the first two and let $k$
be the other one. For each $x\in R$, record a function on
$F_h\times F_3$ taking value $i$ when $x\in U_i$ at the
corresponding member. By [preservation under a swap](Terminal-Accounting.md#components-with-only-singleton-swaps)
the indicator of value $i$ is independent of coordinate $i$,
using connectivity. Values $h$ and 3 cannot both occur.
Indeed a full line of value $h$ and a full line of value 3
would intersect. Therefore the function either takes values
$h,k$ depending only on the third factor, or values $3,k$
depending only on factor $h$. Enumerate precisely these choices
independently at the points of $R$, using multisets by symmetry.
Check $c_i\le4$ everywhere.

If a factor has $s_i=b_i+1$, $b_i>0$, contains every
$b_i$-set, and no point of $R$ ever takes value $i$, use
[the single active layer theorem](Triple-Block.md#the-result).
Indeed fix the other factors. Deleting any point outside
this block and adding in it is colored $i$ by the full lists.
Thus the two hypotheses of that theorem hold.

For the remaining assignments force the exchanges on deleting
each $x\in R$. The additions in its assigned class give
inactive misses and the other two additions give the indicated
colors. Compute the charge with the actual $c_i$, subtracting
the singleton payment once per distinct inactive singleton
exchange. Keep positive totals only.

## Counting ordinary owned faces

Let $M$ be all the misses forced at this stage, $J\subset M$
the active product, and $Y=M-J$ the known inactive sites.
We bound the number of $Y$ with a tricolored complementary
six-set. Enumerate all six-sets $U$ containing a member of
$Y$ and retain only those that could be blank with tricolored
complement. Test that $U$ has no forced colored facet and
that for each color there is a facet of its complement
intersecting all forced sites of that color.

For any five-set $Z\notin M$ lying in some retained six-set
let $d(Z)$ be the number of retained six-sets containing it.
Give each retained $U$ the weight and value
$$
    w(U)=\sum_{Z\subset U,\,|Z|=5,\,Z\notin M}\frac{420}{d(Z)},
     \qquad v(U)=|\{Z\in Y:Z\subset U\}|.
$$
Each positive degree is at most seven, so the weights are
integers. The total weight of actually blank six-sets on
this list is at most $420(89-|M|)$, since only new misses
can contribute and each contributes at most 420 in total.
Sort by $w/v$ and take as many terms as possible within this
budget, including the affordable fraction of the last term.
This maximizes value for the fractional problem by exchange
of any available weight into a lower-ratio term. Round the
bound on value down and cap it at the number of distinct
members of $Y$ touched by the list. Subtracting from $|Y|$
gives a lower bound on the number of ordinary members.

Count owned faces separately at every member of $Y$.
Take as many smallest counts as the lower bound just proved.
The checker verifies that 135 times their sum covers the
remaining charge.

## Replay

The table lists the surviving size triples, products tried,
products passed on to assignment, final positive assignments
and smallest surplus of face payments over the remaining
charge. Repetitions among assignments are allowed.

| Type | $b$ | Sizes | Products | Passed on | Final | Surplus |
|---|---|---:|---:|---:|---:|---:|
| 421 | 010 | 2 | 2 | 2 | 6 | 4552 |
| 421 | 020 | 4 | 6 | 3 | 0 | - |
| 421 | 030 | 7 | 21 | 1 | 0 | - |
| 421 | 100 | 1 | 1 | 1 | 9 | 6757 |
| 331 | 100 | 1 | 1 | 1 | 45 | 4528 |
| 331 | 101 | 3 | 3 | 3 | 63 | 59 |
| 331 | 102 | 3 | 3 | 3 | 57 | 2010 |
| 331 | 112 | 1 | 1 | 0 | 0 | - |
| 331 | 201 | 2 | 6 | 5 | 3 | 11382 |
| 331 | 202 | 8 | 26 | 17 | 7 | 7335 |
| 331 | 302 | 17 | 127 | 1 | 1 | 11040 |

~~~sh
leancap-run python3 -B terminal_accounting.py
~~~
