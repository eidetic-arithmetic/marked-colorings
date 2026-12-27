# Ninety from exterior labels and exchanges between active sites

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Partially color the five-sets on twelve points with three colors,
different on disjoint sets. At each missed five-set $C$ label
each pair of the seven exterior points by the color of the five
other exterior points. Leave the pair blank at a miss. Call $C$
active when some triangle has three different labels.

Assume the following at every active $C$.

1. Every exterior vertex sees exactly two labels. Write $a_C(t)$
   for the label missed at $t$. Every pair with unequal values
   of $a_C$ is labeled.
2. At each $x\in C$ the points $t$ giving an **active** $C-x+t$
   have the same $a_C(t)$, if any.

**There are at least 90 misses.** There is no condition on
inactive misses, no condition on how many colors of substitutions
to inactive misses can occur at one deletion and no requirement
that six-sets through active misses have any colored facet.

Assume at most 89 misses. Group the exterior vertices at each
active miss by $a_C$. All three values occur. As in
[the packing theorem](Positive-Packing.md#the-theorem) use the
sizes $511,421,331,322$ in decreasing order and take components
under swaps preserving the three classes. At a preserving
exchange only the exchanged point is changed in its class.
A different active exchange will be called nonpreserving.

## The four sources of charge

By [positive packing](Positive-Packing.md#the-theorem) only
the following components can contribute positive excess.

| Name | Type | Members | Upper charge per member |
|---|---|---:|---:|
| E | $331$ | 1 | 6514 |
| F | $421$ | 1 | 2674 |
| G | $322$ | 1 | 12514 |
| H | $331$ | 2 | 1978 |

H moves in the singleton. We use these charges with the
[shared singleton columns](Shared-Columns.md#two-triples-and-a-singleton),
so the H charge already includes both the true singleton
swap and the extra reversal. Other components carry a
nonpositive charge and will also finance some of the
payments below. The units are $1/600$ and the required
total excess is at least 146.

Use the [opposite rows](Singleton-Exteriors.md#components-and-opposite-rows)
at a component in this table. For H use the two moving
choices $U$ and write $R$ for the four fixed points. In
the other cases take all five points fixed. A choice of
representatives $T$ at a member $C$ gives a four-set $B$
outside $C\cup T$. At $B$ the three corresponding extensions
are colored, as is the other singleton choice at H.
Every $B+x$ for a fixed $x$ is missed. Indeed a color
there would give a preserving swap by the
[opposite equivalence](Opposite-Swaps.md#a-single-bit-for-several-representative-triples).
These are all extensions of $B$.

For a fixed $x$ call an exterior point $v$ a survivor if
$C-x+v$ is colored. Its color is then $a_C(v)$.
The site $B+x$ is active exactly when all three members
of $T$ survive. Call the row at $x$ a crossing when there
is any such choice. If the three survivor counts are
$m_1,m_2,m_3$, the crossing has $t=m_1m_2m_3$ opposite
members. At H the same $t$ members work for both source
members, since activity of $B+x$ is independent of which
singleton was used. The survivor counts are consequently
the same at both. Varying representatives one at a time
gives preserving swaps between the $t$ members, by the
equivalence applied to the colored extensions of $C-x$.

A crossing to any component uses its four-set $C-x$ as
an opposite four-set. Its colored extensions are exactly
all the survivors. In particular if the component is in
the table, the crossing has $t=1$ or goes to H with $t=2$.
In that case the shared $x$ is fixed at H, since the
extension of $C-x$ by $x$ is missed. The return row
has one survivor in each class when the source is
E, F or G. These two rows determine each other when
both components are in the table, by the description
of the colored extensions. Any specified opposite
four-set determines the source component by complementing
with three differently colored extensions.

We record three useful packing consequences. There are at
most two E components, at most three F components, and
two E exclude F. Indeed the [overlap counts](Isolated-Exteriors.md#how-many-large-members-can-coexist)
apply to their opposite families, of sizes 45 and 40,
with overlap at most 12 when E is involved. E cannot be
adjacent to E or F. A nonpreserving exchange at E could
only reach $511$ by the [two alternatives](Active-Only-Swaps.md#two-alternatives-for-an-active-exchange).
For F with F use [the distance-one extension of the packing
bound](Positive-Packing.md#simultaneous-partners).
Likewise a G excludes E and any second G and allows at
most one F, by the same counts for the family of size 60.

## The erasures and inactive payments

Use [the singleton erasures](Singleton-Exteriors.md#matching-charges)
and reserve **405 per ordinary inactive miss**. At E and H
use the [additional inactive payments](Singleton-Exteriors.md#paying-for-incomplete-substitutions).
At fixed $x$ the missed singleton substitute earns 1685
once per component and saves 1080 in erasures at each member.
Otherwise every missed substitution to one triple earns
$695/2$ per member, increased to $845/2$ when the other
triple survives in full.

These uses are valid even with nonpreserving exchanges.
An exchange into a class of size one or two must preserve
if active, since the other classes use at least five of
six positions. Further, at any nonpreserving exchange from
E or H at $x$, the two other classes consist entirely of
missed substitutions at that deletion, by the
[disjoint alternative](Active-Only-Swaps.md#two-alternatives-for-an-active-exchange).
One is the singleton. Thus when that singleton survives,
all charged substitutions to triples are inactive.
The distinctness argument for the payments is unchanged.
Two adjacent sources among E and H must be in the same
preserving component.

At F assign a deletion to one whole missed class when
possible. Write $c_i$ for the numbers so assigned.
The cross erasures to the smaller two classes reduce the
charge to
$$
                    2674-240\binom{c_2}2-960c_3.              \tag{1}
$$
Use only inactive replacements for the extra cross erasures
at E described below. This ensures the
[incomplete-row check](Isolated-Exteriors.md#an-erasure-with-incomplete-rows)
still holds. In detail, in a table of two unmarked active
rows, an unequal omission with an exchange in the third
class must use a true preserving swap, since otherwise our
rule required the other row to be inactive and marked.
The disagreements then cancel. In all other cases with
colored columns both disagreements are zero. At a blank
column the exchanged vertex and the corresponding endpoint
of the omission have equal missing colors on each row, and
the two values agree across the exchange by the common
split. This is the same witness calculation as in the
[shared-column convention](Shared-Columns.md#a-saving-at-a-common-split).

## The bills from E and H

For H the target is $2\cdot1978/4=989$ for each fixed point,
summed over the two members. For E use
[the size-one targets](Singleton-Exteriors.md#paying-type-331-by-opposite-rows).
A row missing precisely a whole triple with all other
substitutions surviving has target $2535/2$.
Every other row has target 1390. The inactive payments
already suffice for both E and H away from crossings.

At a crossing, the singleton survives. The table gives
payments per member from the two triples and the **additional
bill per opposite member** that suffices. The two counts
$m,n$ are for the triples, in increasing order.

| $m,n$ | Paid per source member | E bill | H bill |
|---|---:|---:|---:|
| $1,1$ | 1390 | 0 | 0 |
| $1,2$ | $2085/2$ | 174 | 0 |
| $1,3$ | 845 | 182 | 0 |
| $2,2$ | 695 | 174 | 0 |
| $2,3$ | $845/2$ | 162 | 24 |
| $3,3$ | 0 | 162 | 110 |

Indeed multiply the last column by $mn$ and add twice
the second column for H. For E add $mn$ times its bill
to one copy of the second column. In the $3,3$ case this
gives at least 60 extra at E.

As in the size-one count, two targets of 1390 suffice
at E along with three lower targets. Three equal full
triple losses save 180 more by erasure. The only possible
remaining shortfall is 54 at a split of two full losses
for each triple and one higher target. A missed singleton
or a $3,3$ row pays this. Otherwise use one missed point
of a triple at the last row, pairing it to that deletion
and its two partners to the two full losses of the same
triple, for an extra 60 in erasures. These are all inactive
substitutions.

Whenever the opposite component is also on the source table,
the only nonzero bill is from E toward H with $t=2$.
Pay this from the surplus $2\cdot1390-989=1791$ at the
return row at H. A return row used in this way will have
no other bill. We will allow the same surplus for returns
from F or G below.

## A sharper ordinary reserve for F and G

Take one root, a G if present, and otherwise an F maximizing
(1) if any F has positive charge. There is only one such
root used in the calculation. Write $d$ for the size of
its opposite family, $e$ for the number of missed exchanges,
and $r$ for the number of crossings. Assign every other
deletion to a whole missed class, using the same assignment
as in (1). For class sizes $s_i$ put
$$
                         e_*=\sum c_i s_i+4r.
$$
At each crossing put $\alpha=m_1+m_2+m_3-3$.
Then $e\ge e_*-\sum\alpha$. There are exactly $\sum t$
active opposite members, distinct even across crossings.
Let $w$ count active sites among the missed exchanges.
Apply [the two extra layers](Isolated-Exteriors.md#counting-all-missed-exchanges)
using all $d+e$ misses in the two families. This gives
$$
 \begin{aligned}
 n_0&\ge 2(d+e)-88-\sum t-w\\
    &\ge 2(d+e_*)-88-r-\sum(2\alpha+t-1)-w,
 \end{aligned}
$$
where $n_0$ is the global count of ordinary inactive misses.
Indeed the two families still meet the root in one and
four points respectively. At an opposite site $B+x$, the
only possible blank extensions add a second point of the
root since all three representatives give colored extensions.
The extra layers and their multiplicity bounds are
independent of which sites in the families are active.

At each crossing send a bill of
$$
                      405(2\alpha+t-1)/t                       \tag{2}
$$
to each opposite member. For the possible counts in
$(4,2,1)$ or $(3,2,2)$ this is at most **912**.
For counts $(m,2,1)$, $1\le m\le4$, it is at most **760**.
The [rate checker](crossing_rates.py) verifies both bounds.
For opposite components on the source table the only
nonzero case is H with $t=2$. The total 1215 is covered
by the surplus 1791 on the return row.

Send a bill of 405 to each of the $w$ active exchange sites,
except other F components. These exchanges are nonpreserving.
By disjointness of the nonswap supports, at G they can
only reach $511$. At F they can reach $511$ or $421$
with the exchange in the four-class at both $421$ ends.
Thus the exception costs at most $2\cdot405$ at F.

With these bills paid the available reserve at G is at
least $405\cdot47$, since $d=60,e_*\ge10,r\le5$.
This exceeds $12514+2674$. At F use
$$
     2(d+e_*)-88-r=32-4c_2-6c_3-r\ge27-3c_2-5c_3.
$$
For $c_2+c_3\le5$ the inequality
$$
      405(27-3c_2-5c_3)-810
       \ \ge\ 3\left(2674-240\binom{c_2}2-960c_3\right)
$$
follows by checking $c_2=0,\ldots,5$ at $c_3=0$, since
the difference increases with $c_3$. This covers every F.

## Capacity of the other components

Each bill from an E or H crossing at a receiving member
$D=B+x$ uses a distinct four-face $B$ of $D$, since the
face determines the source component and the missing point
determines the row. At most two bills can come from E,
since for a fixed root the opposite members are distinct.
A bill (2) from the chosen root also takes one face, so
the total at that member is at most
$$
                     912+2\cdot182+2\cdot110=1496.
$$
A bill of 405 from a nonpreserving exchange cannot be at
the same member as (2), by the intersection size with
the root. Even allowing all five faces for E and H gives
less than 1496 in this case. Thus a component with an
average saving at least 1496 can pay in full.

Type $511$ has this saving. Type $331$ with three or
more singleton choices does too. Repeating the
[nonpositive charge calculation](Positive-Packing.md#which-components-need-a-separate-charge)
for $331$ with average saving below 1496 leaves exactly
the same three exceptions I, J, K. All positive candidates
other than the four sources were already excluded.
The [placement test](Positive-Packing.md#mandatory-sites-and-relative-positions)
against E through H gives the following numbers of surviving
positions. In **none** of these positions does any member
of the exception lie in the source miss family. Thus no
bill is sent there.

| Source | I | J | K |
|---|---:|---:|---:|
| E | 0 | 0 | 0 |
| F | 2 | 0 | 0 |
| G | 0 | 0 | 0 |
| H | 16 | 6 | 0 |

Both repeats are in [the rate checker](crossing_rates.py).
For $421$ with moving singleton, the savings in
[positive packing](Positive-Packing.md#which-components-need-a-separate-charge)
are already at least 1496. Indeed for $b=1,l_2\ge1$
the lower bound is $3120+1080-2674=1526$, and for
$b=1,l_2=0$ use the extra 1440.

## The pair graph at a receiving 421

We are left with a fixed singleton at a receiving $421$.
Write $n$ for the support size of the exterior pair, $f$
for the number of edges, and $d_v$ for its degrees.
The graph is connected and $n\le7$.
The [pair discount table](Shared-Columns.md#a-four-class-and-a-pair)
gives
$$
             d\,g(d-1)\ge3600(d-1)+1800\max(0,d-2)
                              \quad(1\le d\le6).
$$
Consequently if $f>n$ the saving per member is at least
$$
      \frac{3600(2f-n)+3600(f-n)}{f}-2674
              =926+7200(f-n)/f\ge1826 .
$$

For a tree with at least three edges the four-class $S$ is
fixed, by [the tree count](Positive-Packing.md#which-components-need-a-separate-charge).
This includes the three-edge star. Smaller trees were
already excluded or are source components.
For $f=n$ the saving is at least 926. In this case a varying
four-class is possible only for $n=3$. Indeed take support
size $4+b$ with $b\ge1$. For $4\le n\le6$ and $b\le7-n$
the [four-class count](Four-Shapes.md#the-counts) with
$n$ edges on $n$ vertices gives at least 90, taking maxima
at repeated profiles. The checker includes this calculation.

### A fixed four-class

If the four-class $S$ is fixed, the mandatory opposite
sites of the receiver all take three points of $S$.
Their number is
$$
                     4\left(21-\binom{7-n}2-f\right).
$$
At a crossing to this component the source member has
exactly three points of $S$, since deleting the shared
point gives an opposite four-set at the receiver and
the receiver's members avoid $S$. Every mandatory
opposite site of the source thus has at most two points
of $S$. The two opposite families are disjoint.

For a tree of at least three edges the displayed count is
at least 60. No source can cross to it, since even H has
36 opposite sites. A nonpreserving exchange from F also
gives disjoint families. Indeed $S$ consists of the point
removed from F and its two nonswap classes. A mandatory
opposite site of F takes only one point of these classes
and at most the removed point in addition. The count is
again impossible.

When $f=n$ the count is at least 48, excluding E and G
crossings. H has no bill here since only the pair factor
can vary and its nonzero bills require variation in two
classes. More explicitly, the colored extensions of any
opposite four-set in the receiver are the choices of
representatives giving a member of its product. Thus the
two fixed classes give only one survivor each on the source
side. Any remaining bill from F is at most 912 per member,
within the available 926.

### A varying four-class and a triangle

Now the pair graph is the triangle on a three-set $V$.
Each member of the receiving component uses one point of
$V$, uniformly over its product. At a crossing the survivor
counts in the receiver's color order are $m,2,1$. Indeed
the opposite four-set there consists of a triple in the
first support and a point of $V$. The two extensions by
the other points of $V$ both give the pair color, the
fixed singleton gives its color, and the possible completions
of the triple give the first color.

Hence each H bill is at most 24, since $3,3$ cannot
occur in the crossing table. Allow $5\cdot24$ per member
for H. From any one isolated source, at most two thirds
of the receiving members can be used at crossings.
In fact deleting the shared point from the source member
must leave exactly one point of $V$. If it already had
one point there, the receiver must use one of the other
two. If it had two, the receiver uses one of those two.
No other case allows a crossing.

Without a chosen F or G the two possible E sources easily
fit within 926. With such a root, there is at most one E.
For G alone the bill (2) is at most 912 on at most two
thirds of the members, and a nonpreserving exchange to
this receiver is impossible. For F the bill (2) is at
most 760. If the root has two points in $V$, there is
no nonpreserving exchange to the component, since the
removed point would be in the receiver's four-class
and the receiver uses just one point of $V$. With one
point there, all such exchanges must keep that point,
so at most one third of the members receive the 405
bill. With no point there, only this last bill is possible.
Thus a bound on the total bill per member, averaged over
the receiver, is
$$
        120+\tfrac23\cdot182+
           \max\{\tfrac23\cdot912,\ \tfrac23\cdot760+405/3,\ 405\}
                <926.
$$

This accounts for every component. All payments are within
the available savings, contradicting the required positive
excess. The supplementary finite checks replay with

~~~sh
leancap-run python3 -B crossing_rates.py
~~~
