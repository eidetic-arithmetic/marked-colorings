# A singleton exchange pays for the active miss

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The reduction

Consider partial proper three-colorings of the five-sets on twelve
points under the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
There is **no condition on inactive misses or on six-set coverage**.
For an active miss write its three exterior class sizes in decreasing
order. Call the four possibilities $511,421,331,322$.

**If all active misses have type $511$, there are at least 90
misses.** More generally, at most 89 misses would imply
$$
        6874 n_{421}+10114 n_{331}+15514 n_{322}
            \ \ge\ 146+734 n_0+1800 e_{421}+1356 e_{331}.     \tag{1}
$$
Here $n_s$ counts active misses of type $s$, and $n_0$ counts
**inactive** misses $D$ for which no complement of $D+y$ is
tricolored. An active miss is isolated if no active miss differs
from it by one exchange. For $s=421,331$, $e_s$ counts the
exchanges at isolated active misses of type $s$ to the exterior
singleton that give a miss.

Assume at most 89 misses. By [one crossing](Single-Tip.md#reduction-to-opposite-five-point-classes)
and the [exceptional profile](Opposite-Fives.md), no crossing
exists. Every active miss $C$ is terminal. For each $x\in C$
the missed replacements of $x$ form an entire exterior class.
Indeed otherwise a transversal avoiding them gives a crossing
by the [three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).

## Keeping active rows in the matching

Use the [matching list proof](Tricolor-Price.md#one-common-color-and-the-incidence-bits)
with **no erasures**. On an active row the two ends of an
omitted pair $ij$ are ordinary, since every $C+i$ is nonblank.
Choose the bit at $C$ for the pair so that the direct entry is
satisfied at a labeled pair, and with the same formula
$z_i+z_j+[a_C(i)\ne a_C(j)]$ at an unlabeled pair, using
[the split calculation](Winding-Deletion.md#the-incidence-test).
The disagreement at a common neighbor $q$ is then exactly
the indicator that $i,j,q$ are in three different classes.
Indeed all three complementary palettes are ordinary, and
the edge labels avoid the endpoint colors.

Reverse this choice at $511,421$ precisely when $i,j$ represent
the two smaller classes. The direct opposite, always colored in
this case, is then additionally marked. Allow one flag on that
opposite pair as well. These modifications affect no other
opposite-pair test.

For clarity, at an unlabeled pair the two exterior colors at
an active end are equal by hypothesis. Thus the selected bit
is just the sum of the two witness incidences there. As in
[exclusive flags](Exclusive-Flags.md#which-rows-can-pay-for-a-flag),
every common-neighbor entry at an inactive opposite end
agrees with making that flag zero, since its two witnesses
in those extensions have the same color. A tie can be chosen
accordingly. At two active ends the two split equations give
zero. Also the [transfer from $p$ to $z$](Tricolor-Price.md#averaging-and-the-row-calculation)
remains entirely among inactive misses. Indeed the two palettes
at a blank pair facing an active miss are **equal singletons**.

Apply the [weighted cube theorem](Active-Ninety.md#one-cube-inequality)
and [diameter restriction](Separated-Stars.md#distance-five-needs-an-isolated-vertex)
as in the private case. Only the inactive rows have tricolor
tips. Use units of $1/600$ after multiplying the matching
average by $693/8$. The baseline per miss is $21\cdot600+6086$,
and the left side required by the cube inequality is
$2772\cdot600$. Thus 89 misses have a shortfall of 146 units.
By [line four of the row bounds](Separated-Stars.md#the-five-row-bounds)
each inactive row costs at most the baseline, saving at least
$6086-5352=734$ units if counted by $n_0$.

For an active type with classes $s_1,s_2,s_3$, keeping all
direct entries costs $3s_1s_2s_3$ in addition to 21 in the
original units, since each transversal has three choices of
omitted pair. In the reversed cases, on each of the $s_2s_3$
reversed pairs replace $s_1$ by $5-s_1+1+4/5$. This counts
all remaining possible disagreements, the direct mark and
the flag. Hence the following upper bounds on the excess.

| Type | Cost in addition to 21 | Excess in units of $1/600$ |
|---|---:|---:|
| $511$ | $11.8$ | 994 |
| $421$ | $21.6$ | 6874 |
| $331$ | $27$ | 10114 |
| $322$ | $36$ | 15514 |

## A true singleton swap saves twice

Suppose an active $C$ of type $511$ has an active swap
$C'=C-x+t$ to a singleton $t$. Call the other singleton $u$,
and take any of the five remaining exterior points $v$.

* Omit $uv$, and suppose $x$ is paired to $t$. The only
  disagreement is at $t$. In the [square table](Matching-Squares.md#proof)
  the two rows are $C,C'$. By [adjacency](Partial-Lists.md#moving-a-representative)
  the singleton $t$ has become $x$ at $C'$, so the two rows
  have the same disagreement. Their sum vanishes.
* Omit $tv$, and suppose $x$ is paired to $u$. The only
  disagreement is at $u$. The site $C'$ now omits its two
  singleton points $x,u$. Its direct opposite is marked by
  the reversed choice. That opposite is one of the two
  colored columns in the table at $C$.

No extra column mark is needed in either case. The table
requires a marked row as well, supplied by $C$ itself.
Each specified pairing has probability $1/5$ conditional on
retention and omission. These ten savings reduce the charge
by two in the original units, covering the entire excess.
The savings can be taken simultaneously, since every canceled
table needs no mark and every used direct mark is paid even
if it is never needed again.

## An inactive singleton exchange

Suppose $E=C-x+t$ is inactive with $t$ a singleton at $C$.
Let $I,J$ be the two other classes, with sizes $a,b$.
The exterior of $E$ is $I\cup J\cup\{x\}$. Every edge at
$x$ is labeled, by the color of the class opposite its other
endpoint. All edges between $I$ and $J$ are blank by the
three-way rule using $E$ inactive. For $i\in I$, $E+i$
contains the colored $C-x+i$, and likewise for $J$. Thus no
vertex is special. Each incident palette within $I$ contains
the color of $J$ and avoids that of $I$, and conversely.

The list charge $w(E)$ is zero. At a labeled pair this follows
from inactivity. At a pair within a class the two endpoint
palettes lie in the same two colors, so common-neighbor entries
agree. At a cross pair only $x$ is common. The flag count
$h$ and the distinct-singleton count $z$ are each at most
$ab$, since within either class the palettes are nested.
The charge above 21 at this inactive row is consequently
at most $(2/5+17/50)ab$. Beyond the 734 units saved already
there is a saving of
$$
                      5352-444ab.
$$

For each type $511$ without an active singleton swap, take
one such inactive exchange. One exists since five lists
all assigned the large class would make $C+v$ blank for
every $v$ in that class. Take also every singleton exchange
to a miss from an isolated active row of type $421,331$.
All the chosen $E$ are distinct. Indeed $x$ is the unique
vertex of full labeled degree, since every other vertex
misses the entire opposite class. With $E,x$ fixed, two
choices $C=E-t+x$ and $C'=E-t'+x$ would give the active
singleton swap from $C$ to $C'$.

For $511$ the saving $5352-444\cdot5=3132$ covers the 994-unit
excess. For $421,331$ it gives respectively 1800 and 1356
units per chosen exchange. This proves (1).
