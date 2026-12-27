# Ninety with singleton swaps and incomplete exchange lists

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Partially color the five-sets on twelve points with three colors,
different on disjoint sets. At each miss $C$ label each exterior
pair by the color of the remaining five exterior points, leaving
a blank at a miss. Call $C$ active if some triangle has three
different labels.

Assume the [exterior condition](Isolated-Exteriors.md#the-theorem).
At an active miss every vertex sees exactly two labels, and
vertices missing different labels have a labeled pair. Group
the vertices by the label they miss. All three groups occur by
activity. Write the sizes in decreasing order as $511,421,331,322$.
Call the last three types large.

**Suppose that whenever $C$ is a large active miss and $C-x+t$
is active, $t$ is in a singleton exterior class at $C$.
Then there are at least 90 misses.**

This extends the [isolated case](Isolated-Exteriors.md).
Members of type $511$ may swap freely among themselves. Blank six-sets,
missed exchanges to several colors and crossings are allowed,
with no restrictions at inactive misses.

## Components and opposite rows

Assume at most 89 misses. Join active misses that differ by one
exchange. A $322$ is isolated. At $421$ or $331$ with singleton
$t$, an adjacent active $C'=C-x+t$ preserves the classes, with
$x$ replacing $t$. In fact the colors missing at $t$ and $x$
agree by the split $C+t=C'+x$. Write $P,Q$ for the other two
classes at $C$. A point in $P$ cannot move into $Q$ or conversely,
by the label on the pair with $t$, which becomes the label on
the pair with $x$. Both classes survive at $C'$. If $p\in P$
moved to the singleton's color, take a surviving $q\in Q$.
Then the [two alternatives argument](Active-Only-Swaps.md#two-alternatives-for-an-active-exchange)
forces $C-x+p$ active, impossible. Indeed for $B$ outside
$C+t+p+q$ the sets $B+t,B+p,B+q$ have the colors of their
representatives and $B+x$ has the color of $p$ by $C'$.
Thus $B+t,B+x,B+q$ witness the forbidden activity. The other
case follows by symmetry.

Consequently each large component $J$ of type $421$ or $331$
has the form
$$
        C_t=R\cup(U-t),\qquad t\in U,\qquad L=|U|,\quad |R|=6-L.
$$
Here $P,Q$ are fixed and $U$ consists of the possible singletons.
Indeed all members lie in the same six-set and every two are
adjacent. Call $x\in R$ a fixed point. At $322$ put $L=1$
and call all five points fixed.

For a transversal $T$ of the three exterior classes at $C\in J$
put $B$ outside $C\cup T$. Then $B+v$ has the class color of
$v$ for each $v\in T$. For types $421,331$, $B$ depends only
on the two representatives from $P,Q$, so all extensions by $U$
have the third color. At every fixed $x$, $B+x$ is missed,
since a color there would make $C-x+v$ active for the matching
representative $v$. These are all the extensions of $B$.
Write $D_J$ for the misses $B+x$. They are distinct as $B,x$
vary, since the unique fixed point identifies $x$. Their number
is $8(6-L)$ at $421$, $9(6-L)$ at $331$, and $60$ at $322$.

**Crossings.** At fixed $x$ put $F=C-x$. A survivor is an
exterior $v$ with $F+v$ colored. Its color is its class color
since this is the only color allowed by the opposite palette at
$C+v$. Then $B+x$ is active exactly when all three members of
$T$ survive. The reverse implication is immediate. For the
forward implication, $B+v$ forces the color of every $v\in T$
at the active miss $B+x$, so all three pairs are labeled.
Call such a row at $x$ a crossing.

If there is a crossing, all choices of a surviving transversal
give active $B+x$ in one component $K$, by changing the
representatives one at a time. If $K$ is large, the following
statements hold.

* The common $x$ is fixed in $K$. Otherwise the active exchange
  deleting $x$ at $B+x$ would give a colored $F+x=C$ by the
  description of extensions above, since $F$ is a four-set
  opposite $B+x$ with representatives $T$.
* If $K$ has size $M$, the three survivor counts are $1,1,M$
  in some order. Indeed the full list of colored extensions
  of $F$ is exactly the one just described for $K$. The $M$
  choices give all members of $K$. Reversing the roles shows
  that $K$ has a crossing back at $x$ with survivor counts
  $1,1,L$. These two rows, taken over their respective
  components, determine each other uniquely.

For arbitrary $K$, even of type $511$, a crossing at the same
fixed $x$ in two members $C_t,C_{t'}$ gives the same collection
of active $B+x$. In fact their activity is independent of $t$,
and any active $B+x$ requires survival of its corresponding
transversal at **every** $C_t$. Thus the survivor sets in $P,Q$
at a crossing are independent of $t$. Different sources $J$
cannot use the same $B,x$. Indeed the three-color extensions
of $B$ determine $J$ by taking all choices of one representative
per color and complementing.

## Matching charges

Use the [incomplete-row erasure](Isolated-Exteriors.md#an-erasure-with-incomplete-rows)
and its accounting in units of $1/600$. We may erase a direct
cross pair at a large active miss whenever each point of the
third class is paired to a deletion giving a miss at that
particular point. This includes assignments of whole classes,
but allows using incomplete ones too. In the table proof with
$C=A+x$, $E=A+q$ and omitted pair $ij$, if $q$ belongs to the
third class and $E$ is also erased, the two disagreements cancel
by preservation of exterior classes. If $q$ is in an endpoint
class then at a large miss the exchange to $q$ cannot be active,
since this class contains at least two points. These are all
changes from that proof. For exchanges within $511$ only
same-class pairs are erased, as there. The virtual witnesses
on blank extensions, inactive flag bounds and transfers are
unchanged.

As before, the total excess must be at least 146. Write $b=L-1$.
The following are upper bounds on excess **per member**, averaged
over a component, before any charges to inactive rows.

| Type | Upper bound |
|---|---:|
| $511$ | $-3086$ |
| $322$ | $12514$ |
| $421$ | $2674-3120b$ |
| $331$ | $6514-2160b-v_b$ |

Here $v_0=0$, $v_1=216$, $v_2=864$, $v_3=1800$ and
$v_b=0$ for $b\ge4$. To see the linear terms, pair each true
singleton exchange first with the erasure of an omitted pair
from the other two classes. Then apply the
[true swap discounts](Active-Erasure.md#savings-on-a-component).
These save $960+2160$ at $421$ and $1080+1080$ at $331$
per true exchange. The discounts use only class preservation,
the two colored columns at unequal classes, and the specified
reversed choices for $421$.

For $v_b$ use the [extra reversal](Terminal-Accounting.md#a-reversal-using-the-true-singleton-swaps)
for $1\le b\le3$. We take no cross erasures involving the
singleton at these members, so there is no overlap. The argument
uses only true swaps, with the other two classes fixed. In the
notation there the saving is
$1800(3b/5-(4/5)(1-\binom2b/\binom5b))$.
The direct opposite remains marked even when some other
extensions are blank.

At a fixed $x$ with the singleton substitution missed, we
also erase for that substitution, saving $1080$ at each
$331$ member. For isolated $421$ we retain the more precise
bound from [the isolated proof](Isolated-Exteriors.md#the-prices),
$$
                     2674-240\binom{c_2}2-960c_3,             \tag{1}
$$
where $c_i$ counts deletions assigned a whole missed class $i$.
Only one assignment per deletion is used.

## Paying for incomplete substitutions

In addition to a reserve of **405** at every ordinary inactive
miss, we use the following payments to type $331$. Ordinary
means no extension has a tricolored complementary palette.

1. At fixed $x$ the missed singleton substitution
   $E=(R-x)\cup U$ pays **1685** once for the whole component.
2. At fixed $x$ where the singleton survives, each missed
   substitution $E=C_t-x+p$, $p\in P\cup Q$, pays **$695/2$**.
   If all points of the class opposite $p$ among $P,Q$ survive,
   this increases to **$845/2$**.

All these substitutions are inactive, by the definition of
fixed points. In the first case $x$ is the unique vertex of
full labeled degree in the exterior of $E$. The two triples
$P,Q$ see opposite labels at $x$ and all edges between them
are blank. Indeed such an edge would give a colored $B+x$.
Therefore $E$ has a unique component receiving the first
payment, since $E,x$ determine the adjacent possibilities for
$C_t$.

For the second payment $x$ sees exactly two labels, say $i,j$.
It has groups of neighbors of sizes three and one joined to
it by labels $i$ and $j$, respectively, with all edges between
the groups blank. These are the other two classes at $C_t$,
and again the blanks are $B+x$. For the higher rate, incident
labels at points of the first group avoid $j$, and those of
the second avoid $i$, by their colored substitutions. Call $x$
eligible for the second payment if the two groups exist,
and eligible for the higher rate if they also have this
avoidance.

At any one $E$ the second payments use distinct centers $x$.
Otherwise two active sources $E-p+x,E-p'+x$ would exchange
to a nonsingleton class. The four-sets $E-p$ are also distinct
since the source deletes a fixed point. Hence there are at
most five such payments. The first payment cannot coexist
with the second. Its center cannot be a center for the second
payment, by the same adjacency argument. Nor can it be in
either of the groups for any other center since it has no
blank edges. Every other vertex has at most two labeled
neighbors besides this center.

For verification use [the row calculation](singleton_exterior_rows.cpp).
Let $d$ be the inactive charge above the basic mark from
[line four](Separated-Stars.md#the-five-row-bounds).
The calculation uses the same enumeration and charge as
[the earlier owner calculation](Terminal-Accounting.md#components-with-only-singleton-swaps).
The first configuration gives $d\le3996$, which covers
$1685+405$. For $n\le5$ eligible centers of which $k$ qualify
for the higher rate, it verifies
$$
     2(6086-d)\ge695n+150k+810[E\text{ ordinary}].
$$
For each label order try the point of the group of size one,
counting candidates for the larger group joined to that
point by blanks. Repeat after removing points violating
avoidance. Check each $n$ with the largest possible $k$.
Here are the row counts and minimum differences.

| $n$ | Rows | Minimum |
|---:|---:|---:|
| 0 | 20,343,979 | 0 |
| 1 | 4,154,448 | 301 |
| 2 | 367,077 | 0 |
| 3 | 9,891 | 1243 |
| 4 | 188 | 710 |
| 5 | 0 | |

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra singleton_exterior_rows.cpp -o /tmp/se_rows
leancap-run /tmp/se_rows
~~~

## Paying type 331 by opposite rows

Only sizes $L=1,2,3$ have positive bounds. Here is the target
per fixed $x$ per member, with a distinction at $L=1$.

| $L$ | Bound per member | Fixed points | Target |
|---:|---:|---:|---:|
| 1 | 6514 | 5 | $2535/2$ for exactly three missed substitutions in a whole triple, otherwise $1390$ |
| 2 | 4138 | 4 | $2069/2$ |
| 3 | 1330 | 3 | $1330/3$ |

In the first row the lower target requires survival of every
other substitution. If the singleton is missed its payment and
the extra erasures suffice for all $L$, exceeding the target
by at least 60 at $L=1$. Otherwise, away from crossings, a
whole triple is missed. If it is the only loss it yields
$3\cdot845/2$, and four or more losses yield at least
$4\cdot695/2=1390$.

At a crossing let $m,n$ be survivor counts in $P,Q$, ordered
with $m\le n$. The following are available per member from
the second payment alone.

| $m,n$ | Available |
|---|---:|
| $1,1$ | 1390 |
| $1,2$ | $2085/2$ |
| $1,3$ | 845 |
| $2,2$ | 695 |
| $2,3$ | $845/2$ |
| $3,3$ | 0 |

If the opposite component has type $511$, take 250 per active
$B+x$, giving an additional $250mn$ for the whole source row.
Adding this to $L$ times the table entry reaches $L$ times
the target in all cases. At $L=1$ it exceeds the target by
at least 60 when $m=n=3$. Each $511$ member pays at most
five times, since $B,x$ determine the source.

For an opposite large component of size $M$, the entry is
$1,M$. If $M=1$ there is no deficit. If the opposite type is
$331$ with $M=2,3$, use the table in both directions.

* For sizes $1,2$ the deficit $695/2$ is covered by
  $2(1390-2069/2)=711$ at the second end.
* For sizes $1,3$ the deficit 545 is covered by
  $3\cdot1390-1330=2840$.
* For sizes $2,3$ the deficit $2069-2\cdot845=379$
  is covered by $3\cdot2085/2-1330$.

Equal sizes already suffice. An opposite $421$ of size two
need only pay $695/2$ when $L=1$. A $421$ of size three pays
at most 545 per fixed point, well within its surplus of
$3(6240-2674)$ even over all three points. We verify the
size-two capacity below.

To finish size one, if at least two targets are 1390 the
sum suffices. Otherwise at least four deletions miss exactly
one whole triple. If three miss the same triple, erase also
when those three are paired to it. This saves at least
$3\cdot600/\binom53=180$, enough even for five lower targets.
In the remaining split of two and two the deficit is 54.
If the fifth row misses the singleton or has six nonsingleton
survivors, the noted surplus covers this. In the latter case
a crossing has opposite type $511$ since two groups have
multiple survivors. Otherwise the fifth row misses at least
one point of a triple. Erase also when this point is paired
to the fifth deletion and the two others to the two deletions
missing this whole triple. This saves
$3\cdot600\cdot2/(5\cdot4\cdot3)=60$.
Thus all $331$ charges are covered, subject to the one
capacity check.

## Packing the isolated members

For two large components take representatives $C,C'$. Apply
the [overlap computation](Isolated-Exteriors.md#how-many-large-members-can-coexist)
to their $D$ families. These are contained in the families
using all five points of the representatives. The case of a
common four-set $B$ is still excluded by the colored extensions
determining the component. Thus the same upper bounds hold.
In particular at distance four the overlap is at most four.
This proves the size-two capacity check. Two isolated $331$
members crossing to the same size-two $421$ would give a union
of size at least
$$
                    45+45+32-12-4-4>89.
$$
Each fixed point uses one opposite row, and an isolated
member crosses to a given component at most once since the
intersection with every opposite member is exactly the shared
point. Thus the size-two $421$ pays at most $695/2$ from its
surplus $2\cdot446=892$. If it does so it cannot also cross
to an isolated $421$ or $322$, by the same union estimate
with one 45 replaced by at least 40.

We sharpen the packing of isolated $421$ members. Write
$S,A,\{t\}$ for their exterior classes of sizes $4,2,1$.

**At most three have the same $S$.** For any $s\in S$ and
$a\in A$, the four-set $(S-s)+a$ has exactly three colored
extensions, by $s$, the other point of $A$, and $t$.
Thus different members with this $S$ have disjoint pairs $A$,
since a common four-set determines the member. Also $t$
cannot belong to the pair $A'$ of another. Otherwise
$(S-s)+t$ has extensions by both points of $A$ as well as
by $s$ and the other point of $A'$. So all pairs must leave
at least one outside point in the eight, proving the bound.

**Distinct $S$ give overlap at most eight.** Use the factors
$f,f'$ in the overlap computation cited above. At distance
two, a repeated class gives factor two supported on at most
four pairs. Support size greater than two then requires
repetition of the class of size two. If both factors have
this form, the supports are stars on the five remaining
exterior points, with common center only when $S$ is the
same. If either factor is at most one, the product sum is
at most eight as well. At distance three a sum above eight
would require both factors two on more than two common points.
Both absent classes must then be of size four and occupy the
same remaining four points. The other distances already
satisfy the bound.

Four isolated $421$ members would therefore have total pair
overlap at most $3\cdot16+3\cdot8=72$, giving union size at
least 88. If a pair is at distance four its bound improves
by at least four. Otherwise all four roots are outside the
union. Either way there are too many misses.

Moreover **if three isolated $421$ members exist, none crosses
to a size-two large component**. Call the crossing member $C$
and the opposite component $K$.
Their overlap is at most four. For each other isolated $421$
member $Z$ the sum of its two overlaps with $C,K$ is at most
20. Indeed if it has the same four-class $S$ as $C$, any
representative of $K$ has the form $(S-s)+a+x$ with $a\in A$
and $x$ the shared point. This representative meets $Z$ in
at most two points, and at distance three there is zero
overlap since three points in $S$ cannot be made part of a
transversal by deleting just one. Thus the overlap with $K$
is at most four. The same reasoning works in reverse if
$K$ has type $421$ and shares its four-class with $Z$.
In all other cases the bounds are eight with $C$ and at
most twelve with $K$, using the distinct-class bound on a
representative when $K$ has type $421$. Hence the union has
size at least
$$
                3\cdot40+32-4-2\cdot20-16=92.
$$

Finally, as in the isolated case, a $322$ excludes a second
$322$ and also excludes two isolated $421$ members, since
$60+40+40-3\cdot16>89$.

## The ordinary reserve

Only isolated members of types $421,322$ remain to be paid.
We use one such member $C$ as the root of a count of ordinary
inactive sites, keeping the payments already made. Use the
[two extra layers](Isolated-Exteriors.md#counting-all-missed-exchanges)
with all missed exchanges at $C$. Assign each deletion to
one whole missed class if possible. Let $c_i$ count assignments,
$s_i$ be the class sizes, and $r$ count unassigned deletions.
The unassigned deletions are precisely the crossings. Put
$t(x)$ equal to the number of surviving transversals at a
crossing and $h=\sum_x(t(x)-1)$ over them. Write $d=|D_C|$
and $e_*=\sum_i c_i s_i+4r$.

The number $e$ of missed exchanges is at least $e_*-h$
since the sum of three positive survivor counts is at most
two plus their product. Of $d+e$ misses in these two families,
exactly $r+h$ are active. As in the cited count, any blank
extension witnessing nonordinary status in these families
requires four further misses in one of two disjoint layers.
Each is used at most twice, and each extension can disqualify
at most two sites. Blank $C+v$ itself has only two opposite
colors. Thus the ordinary inactive count satisfies
$$
          n_0\ge 2(d+e_*)-88-r-3h.
$$

For every contribution $t(x)-1$ to $h$, seek replacement
funds of $3\cdot405=1215$ per unit from the opposite row.

* At $511$ every opposite member retains at least
  $3086-5\cdot250=1836$. The $t(x)$ members here are
  distinct over all crossings of the selected root.
* At an opposite large component of size $M$ we have
  $t(x)=M$, and the row back to $C$ has three single
  survivors. It was used only for its own payment.
  At $331$ of size two or three the surplus on this row
  is respectively 711 or 2840 by the crossing table.
  At $421$ of size two the full surplus 892 remains,
  by the capacity check above.
* At $421$ of size three, even after all $331$ payments
  the surplus is at least $3(6240-2674-545)$.
  At size four both types have at least $4\cdot1766$
  surplus and cannot finance an opposite $331$ crossing
  since that would require four survivors in a triple.
  Larger sizes cannot occur opposite $C$.

Each opposite large component is used at most once by this
root. Thus the only possible shortfall is at most
$1215-711=504$ per crossing to a size-two large component.
If $q$ counts these crossings, the total still available is
at least
$$
                  405[2(d+e_*)-88-r]-504q.                     \tag{2}
$$

If a $322$ occurs, choose it. Then $d=60,e_*\ge10$, so
(2) is at least $405\cdot47-504\cdot5>12514+2674$.
Otherwise take an isolated $421$ maximizing (1), if any.
The bracket in (2) is
$32-4c_2-6c_3-r\ge27-3c_2-5c_3$.
For three isolated $421$ members, $q=0$ by the packing
bound. With at most two use $q\le5-c_2-c_3$. In either case
(2) covers all remaining charges, since for $j=2,3$,
$$
 405(27-3c_2-5c_3)-504[j=2]\,(5-c_2-c_3)
 \ \ge\ j\left(2674-240\binom{c_2}2-960c_3\right).
$$
The difference increases with $c_3$ and is positive at zero
for each $c_2=0,\ldots,5$. This contradicts the required
146 units of excess, proving the theorem.
