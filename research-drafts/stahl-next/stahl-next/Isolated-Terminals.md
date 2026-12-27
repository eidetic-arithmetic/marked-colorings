# Blank six-sets around isolated active misses

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Result

Consider a proper partial three-coloring of the five-sets of
twelve points under the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
**If every active miss of exterior type $421$ or $331$ is
isolated, then at least 90 sites are missed.** Here isolated
means no active miss differs from it by one exchange.
There is no restriction on the number of active misses or
on components of types $511,322$. Inactive misses are unrestricted.

Assume at most 89 misses. By the [singleton reduction](Singleton-Transfers.md#the-reduction),
there is no crossing and we need to fund only the three types
$421,331,322$. A [nontrivial component of type $322$](Terminal-322.md#the-colored-exchanges-finish-every-nontrivial-component)
is already impossible. Thus all three types are isolated.
Call their members roots.

## Two extra layers

For a root $C$, let $V$ be its seven-point exterior, partitioned
into classes $P_i$ of sizes $s_i$ in decreasing order. Write
$U_i\subset C$ for the points whose missed replacements are
exactly $P_i$ and $c_i=|U_i|$. These partition $C$, each $c_i\le4$
because every $C+t$ has a colored facet. Write
$$
 \begin{aligned}
 D_C &=\{B+x : B=V-T,\ T\text{ a transversal},\ x\in C\},\\
 E_C &=\{C-x+t:x\in U_i,\ t\in P_i\},\\
 M_C &=\{C\}\cup D_C\cup E_C .
 \end{aligned}
$$
Both $D_C$ and $E_C$ consist of inactive misses by isolation
and the [three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).
Their sizes are
$$
            d=5s_1s_2s_3,\qquad e=\sum c_i s_i .
$$
Every $B+t_i$ is colored $i$ for the representatives of $T$,
and every $C-x+t$ with $t\in P_i$ and $x\notin U_i$ has color $i$.

Call a six-set blank if none of its facets is colored.
Write $N_j(C)$ for the number of misses meeting $C$ in $j$
points. The number of incidences of a member of $D_C\cup E_C$
with a blank six-set containing it is at most
$$
                              N_2(C)+N_3(C).                  \tag{1}
$$

* For $B+x$ the added point must be a second point $y\in C$.
  Four facets $B-v+x+y$ for $v\in B$ must also be misses.
  Each meets $C$ in two points. From one such facet the pair
  $x,y$ is recovered, and there are at most **two** choices
  of $v$. Indeed $B$ has class sizes $s_i-1$, so only the
  deficient class can supply $v$, leaving two choices there.
  Each blank six-set counts twice on $D_C$ and needs four
  of these facets, proving the bound $N_2(C)$.
* For $C-x+t$ with $x\in U_i$, the added point must belong
  to $P_i-t$. Indeed adding $x$ gives a nonblank six-set
  and adding any other class gives a colored exchange.
  Again the six-set counts twice on $E_C$ and uses four
  additional facets. These have three points of $C$ and the
  two added points. Each facet belongs to at most two such
  six-sets, since the deleted point $x$ is one of the two
  missing points of $C$. This gives $N_3(C)$.

A tricolored complement requires a blank six-set. Thus for
the number $n_0$ in the singleton reduction we have
$$
           n_0\ge d+e-N_2(C)-N_3(C)\ge 2(d+e)-88 .             \tag{2}
$$
This settles the case of one root. For $322,331$ the last
bound is at least 52,16 respectively, so $734 n_0$ covers
the entire excess $15514,10114$. For $421$ it is
$2+6c_1+2c_2$, giving
$734 n_0+1800c_3\ge6874$ since $c_1+c_2+c_3=5$.
All three cases contradict the extra 146 required there.

## Two roots

Here are the finite checks for two distinct roots $C,C'$.
The [pair calculation](isolated_pairs.cpp) needs no SAT solver.
It checks only the forced sites just described. The entries
count pairs after the indicated normalization, including repeats
under some permutations.

| Types | Pairs left | Needing the refinement below | Maximum overlap of the two $M$ |
|---|---:|---:|---:|
| $322$ and any | 0 | 0 | |
| $331,331$ | 0 | 0 | |
| $331,421$ | 588 | 0 | 16 |
| $421,421$ | 18,231 | 74 | 20 |

Among the $421,421$ pairs the maximum is 16 unless the
four-point classes agree, the singleton classes agree, and
the two-point classes are disjoint. Call pairs meeting these
three requirements aligned.

For the calculation fix $C$ to be the first five points,
fix one exterior partition of the stated sizes, and use initial
consecutive groups for $U_i$ with all allowed counts. Permutations
within the six groups allow $C'$ to use initial segments within
each. Try every ordered exterior partition at $C'$ of the given
sizes, then all assignments to its three groups with counts at
most four. The second root cannot meet the first in four or
five points or be one of its forced sites. Discard a conflict
between a forced miss and a forced color, and require
$|M_C\cup M_{C'}|\le89$. Try all six permutations of the second
colors, needing consistency on common sites and different colors
on disjoint sites between the two lists.

Two further filters concern the four-sets $B$. Each has
**exactly** three colored extensions, recovering $T$ and
therefore $C$. No member of $D_C\cap D_{C'}$ can therefore
use a point of $C\cap C'$, since removing it recovers the
same $B$. If $C,C'$ are disjoint, then $E_C\cap D_{C'}$ is
empty. Indeed the added point at $C$ would have to be the
point of $C'$ used by that member of $D_{C'}$. Deleting it
would give $C-x$, with only two colors on its extensions.
Apply this also with the two roots reversed.

For every surviving pair let $H=M_C\cup M_{C'}$. In (2)
use the upper bound
$$
       N_2(C)+N_3(C)\le89-|H|+
          |\{Z\in H: |Z\cap C|\in\{2,3\}\}|
$$
and likewise at $C'$. Take the larger lower bound on $n_0$.
If needed, refine by using only the blank six-sets $B+x+y$
in (1). Give each such candidate a price equal to the number
of its four additional facets not already in $H$. At most
$2(89-|H|)$ units are available in total by the same
multiplicity-two argument. Sort the prices and fit as many
as possible, say $a$, within the budget. This proves
$n_0\ge d-2a$. Use both roots separately.

In every surviving case the resulting $734 n_0$ plus the
two singleton savings in (1) of the
[singleton reduction](Singleton-Transfers.md#the-reduction)
covers the two excesses. This excludes exactly two roots.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra isolated_pairs.cpp -o /tmp/isolated_pairs
leancap-run /tmp/isolated_pairs
~~~

## Three roots

Any triple containing $331$ would already cost at least
$53+47+47-16-16-20=95$ misses, by the pair bounds and
$|M_C|=1+d+e$. A triple of type $421$ has
$|M_C|=46+3c_1+c_2\ge47$ at each root.

For an aligned pair the two roots are the complements of
their disjoint two-point classes in the same seven-point
set. The $D$ families overlap in exactly 16 sites, each
using three of the common four-point class and one point
from each two-point class. There is no overlap of $D$ with
$E$ since $E$ uses at most one point of the four-point class.
For roots indexed by $i,j$ write $a_{ij}$ for the number
of points of the two-point class of $j$ assigned at $i$
to its own two-point class. The $E$ families overlap in
$a_{ij}a_{ji}$ sites. Indeed a common neighbor has to remove
one point of each difference in the two roots to reach their
common three points and one point of each difference.

If at most one pair is aligned, the union has size at least
$3\cdot47-20-16-16=89$. Equality requires all three sizes
47 and an aligned overlap 20. But size 47 forces $c_2=1$,
so the aligned overlap is at most 17.

Otherwise all three share the same four-point and singleton
classes. The two-point classes must be pairwise disjoint
by isolation. Thus $\sum_{j\ne i}a_{ij}\le c_2(i)$.
Since $a_{ij}a_{ji}\le a_{ij}+a_{ji}$ for integers from
zero to two, all overlaps beyond $3\cdot16$ are paid by
the $c_2$ terms in the individual sizes. The union has size
at least $3\cdot46-3\cdot16=90$. No triple is possible,
finishing the proof.
