# Ninety without monochromatic exchange lists

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Partially color five-sets on twelve points with three colors,
different on disjoint sets. At a missed five-set $C$ label
exterior pairs by the colors of the remaining five exterior
points, leaving a blank at a miss. Call $C$ active when its
graph has a rainbow triangle.

Assume that at every active miss each exterior vertex sees
**exactly two labels**, and that a pair of vertices missing
different labels is labeled. Group the seven vertices by
the label they miss. The three groups are nonempty, since
the edges of a rainbow triangle force three different groups.
Write their sizes in decreasing order, as $511,421,331,322$.
Call the last three types large.

**If no active miss differs from a large active miss by one
exchange, there are at least 90 misses.** The $511$ misses
may have arbitrary exchanges among themselves. Blank six-sets
through active misses are allowed. There is no assumption
on the colors or number of missed exchanges at any deletion,
including on rows that admit a crossing.

The exterior hypothesis is equivalent to the first
[active condition](Terminal-Accounting.md#the-theorem) with
the requirement of nonempty extension palettes dropped and
with a color avoiding the opposite palette specified even
on empty extensions. Indeed, at
$C+i$ the palette on the opposite side is exactly the two
labels seen at $i$, so any colored facet has the indicated
group color. On a cross pair the label is the third color.

## An erasure with incomplete rows

Use the [matching accounting](Singleton-Transfers.md#keeping-active-rows-in-the-matching),
assuming at most 89 misses. Here are details for blank
extensions. At an active $C$, write $a_C(i)$ for the group
color of $i$. A blank extension $C+i$ has a complementary
palette of two colors, so take its witness bit $z_{C,i}$
to be the virtual bit of color $a_C(i)$ satisfying the
[split equation](Winding-Deletion.md#the-incidence-test)
against the colored facets of the complement. This exists
because their bits distinguish the two colors. On a nonblank
extension use its ordinary witness bit. These choices depend
only on the split side $C+i$.

At all active rows keep the direct bit on the omitted pair
$ij$, meaning $z_{C,i}+z_{C,j}+[a_C(i)\ne a_C(j)]$, except
for type $421$ with the two smaller classes represented.
Reverse in that case, paying for the opposite mark and flag.
At a blank pair of an active row the group colors are equal.
The opposite miss has two endpoint palettes contained in
that singleton. It is inactive and can choose to avoid a
flag, since all its common neighbors give precisely this
choice, with a tie available if there are none. Also no
inactive pair of distinct doubleton palettes can face an
active row. Thus the inactive transfers and flag bounds
continue to apply. No endpoint at an active miss has a
tricolored complement.

At each large active $C$ write $P_i$ for the exterior
classes with sizes $s_i$. At a deletion of $x$ choose any
one class consisting entirely of missed replacements, if
one exists, and otherwise leave $x$ unassigned. Write $U_i$
for the points assigned to $P_i$ and $c_i=|U_i|$.
The $U_i$ need not exhaust $C$.

On each matching erase every active mark with a same-class
omitted pair. At large misses erase also a direct mark on a
cross pair if every point of the third class is paired to
one of its assigned points. We verify the
[erasure argument](Active-Erasure.md#checking-the-tables)
with these weaker hypotheses.

Use its table notation $C=A+x$, $E=A+q$, columns
$B+i,B+j$, and omitted pair $ij$ at $C$. Suppose $C$ is
erased and $E$ unmarked. When $q$ is outside the classes
of $i,j$, both columns are colored. If the classes differ,
$E$ must be missed by the assignment rule, contrary to
isolation of the large row since $E$ would have to be active.
If the classes agree, the two column colors agree.
Consequently both row disagreements are zero. Indeed if
$E$ is also erased then $C,E$ have type $511$ and both
omitted pairs are same-class.

Now take $q$ in the class of $i$, of color $a$. If $E$ is
also erased, both omitted pairs are same-class and
$a_E(x)=a$, since $E+x=C+q$ has the same two opposite
labels. If both columns are colored, the row sums vanish.
If a column is missed, the two omitted vertices at $E$
also have color $a$ there, by the blank-pair condition.
If $E$ is colored, it has color $a$ and again a colored
column causes no difficulty, by the split computation in
[the endpoint case](Active-Erasure.md#a-point-in-an-endpoint-class).

Take a missed column $G=B+j$, interchanging equal-class
endpoints if necessary. Set $H=A+i$. The sum needed at
$G$ is
$$
 w(G+q)+w(G+x)+z_{C,i}+z_{E,i},                               \tag{1}
$$
taking $z_{E,i}$ to be the actual colored bit for colored $E$.
This is exactly the same computation as in the endpoint case.
The witness bits on $C+q=E+x$ agree, even on a blank extension.

Here $H$ might be missed even when $E$ is colored. The
complementary palette at $G+q$ is empty or singleton $a$,
so $G$ is inactive. At $G+x$ the complementary palette
contains $a$ when $E$ is colored, and is empty or singleton
$a$ otherwise. If $a$ is discarded on a tricolored side
$E+i$, then $E$ is already marked. Thus when there are
common-neighbor entries at $G$, the first labels all equal
$a$ and the second use at most two colors including $a$.
All these entries agree with (1), since the second witness
bit there is the bit for $a$. The direct entry if present
also agrees.

When $H$ is missed, its extensions $H+x=C+i$ and
$H+q=E+i$ have the two specified actual or virtual witnesses
of color $a$. At both endpoints all incident labels avoid
$a$. Thus its common-neighbor entries agree with the sum
$z_{C,i}+z_{E,i}$ by the split computation. If $H$ is
active, both group colors are $a$, so it already uses this
sum. These choices give flag zero. In a tie there is no
ambiguity across tables. The side $C+i$ has the prescribed
actual or virtual color $a$ determined by its opposite
doubleton. If both sides have this property their colors
agree whenever (1) is required, since any second side with
a colored $E$ contains color $a$. And the reverse requirement
at $H$ is impossible because $H$ has an endpoint with a
doubleton palette. This verifies the erasure. No erased
mark meets a full star of the tricolor construction.

## The prices

Use the same units of $1/600$ as in
[the accounting inequality](Terminal-Accounting.md#the-accounting-units).
Each miss gets an allowance of $6086$ above the basic mark
charge, and the sum of excesses must be at least 146.
An inactive miss has nonpositive excess, saving at least
734 if it is ordinary, meaning that no complement of one
of its extensions is tricolored. Write $n_0$ for the
ordinary inactive count. At each active miss the preceding
erasures and the original list estimates give the following
upper bounds on its excess.

| Type | Bound |
|---|---:|
| $511$ | $-3086$ |
| $421$ | $2674-240\binom{c_2}2-960c_3$ |
| $331$ | $6514-1080c_3$ |
| $322$ | $12514$ |

Indeed type $511$ costs $15-10$ in addition to 21 in the
original units. For the other three types the same-class
erasures save $7,6,5$ respectively. For $421,331$ we also
use [the conditional pairing count](Active-Erasure.md#the-rule)
for the displayed cross-pair savings.

## Counting all missed exchanges

Fix a large active $C$, and take $T$ with one representative
$t_i$ of each group. Write $B$ outside $C$ and $T$. Then
$B+t_i$ has color $i$. For every $x\in C$ the site $B+x$
is missed, since color $i$ there would make $C-x+t_i$
active by three differently colored extensions at $B$.
In particular $B$ has exactly three colored extensions.

Let $M_x$ be **all** the exterior points producing a miss
on deleting $x$. Then $B+x$ is active exactly when $T$
avoids $M_x$. Indeed in that case the three replacements
are colored $i$ at $t_i$, giving activity. Conversely the
extensions of $B+x$ using the representatives have their
indicated colors by $B+t_i$. Activity therefore forces the
three corresponding exterior pairs to be labeled, as required.

Write $r$ for the number of unassigned $x$. At each such
$x$ the number of transversals avoiding $M_x$ is
$t(x)=\prod_i |P_i-M_x|\ge1$. Put
$h=\sum_{x\text{ unassigned}}(t(x)-1)$. If $t(x)>1$
the corresponding active sites $B+x$ are connected by
single exchanges of representatives. They must all have
type $511$ by isolation. The pairs $T,x$ give distinct
sites, so at least $h$ active sites of type $511$ occur.

Write $D_C$ for all the $B+x$ and $E_C$ for all missed
exchanges from $C$. We have
$$
 d=|D_C|=5\prod_i s_i,\qquad
 e=|E_C|\ge e_* -h,\qquad
 e_*=\sum_i c_i s_i+4r .
$$
For the last inequality use
$\sum_i |P_i-M_x|\le3+t(x)-1$ on unassigned rows.
There are $r+h$ active members of $D_C$, and none in $E_C$.

As in [the two-layer count](Isolated-Terminals.md#two-extra-layers),
a blank extension of $B+x$ must add a second point of $C$.
It uses four more misses meeting $C$ in two points, and
each can occur in at most two such extensions. At an
exchange $C-x+t$ there is one new possibility. Adding $x$
can give a blank six-set $C+t$ if every deletion admits
$t$ as a missed replacement. But its complement has only
two colors, so it costs nothing in the ordinary count.
Every other blank extension adds a second point of $M_x$,
uses four sites meeting $C$ in three points and has
multiplicity at most two at each such site. Thus
$$
 n_0\ge 2(d+e)-88-r-h\ge 2(d+e_*)-88-r-3h .
$$
Consequently the total savings from ordinary inactive and
$511$ active misses are at least
$$
                   734\,[2(d+e_*)-88-r],                        \tag{2}
$$
since $3086>3\cdot734$. We may use this estimate for any
**one** large member.

## How many large members can coexist?

For distinct large members $C,C'$ put
$X=C-C',\ Y=C'-C,\ Z$ outside their union, $p=|X|=|Y|\ge2$.
A member of $D_C\cap D_{C'}$ uses one point of each of
$X,Y$ and three points of $Z$. Indeed a common point of
$C,C'$ would identify the same four-set $B$ at both ends,
hence the same three colored extensions and the same root.
Thus there is no overlap for $p=5$.

For each $(4-p)$-set $W\subset Z$, let $f(W)$ count
$y\in Y$ such that $(Y-y)\cup W$ is a transversal at $C$.
Define $f'$ by exchanging ends. The overlap is
$\sum_W f(W)f'(W)$, using $Z-W$ as the three selected points.

* For $p=4$ each factor is at most two, giving overlap at
  most four. This is the only distance where either active
  member can belong to the other's $D$.
* For $p=3$, if $Y$ is a transversal, $f$ is one everywhere.
  Otherwise $f$ can be nonzero only for multiplicities
  $2,1,0$ in $Y$, and is then two at points of the absent
  class and zero elsewhere.
* For $p=2$, if $Y$ uses different classes then $f\le1$
  and is supported on at most six pairs, since $W$ needs
  one point from a specified class and one from its complement
  within the five points of $Z$. If $Y$ is in one class,
  $f$ is two on all pairs across the two others, zero elsewhere.

Hence overlaps for $421,421$ are at most 16, those with
a $331$ at most 12, and those for $322,322$ at most 24.
For $322,421$ use 16. For example in the last bullet a
repeated class at a $331$ member must have size three,
leaving just three pairs across the two other classes.

A $322$ member cannot coexist with another $322$ or a $331$
by the $D$ sizes alone. It also excludes two $421$ members
by inclusion and exclusion, since $60+40+40-3\cdot16>89$.
Thus even allowing one, (2) at $322$ gives at least $734\cdot47$ since $e_*\ge10$,
more than $12514+2674$.

Two $331$ members exclude a third large member by the same
union bound, since $45+45+40-3\cdot12>89$.
With one $331$ member there can be at most three $421$ members.
Otherwise take four of them with the $331$. The sum of the
five sizes is 205 and the sum of pair overlaps at most
$4\cdot12+6\cdot16=144$. For a site of multiplicity $m$
use $3[m>0]\ge2m-\binom m2$. This gives union size at
least 89, and if any selected root belongs to the union,
one pair has overlap at most four, improving the bound
beyond 89. Otherwise the five roots are extra.

Finally there are at most six $421$ members. Among seven,
let $t$ count pairs at distance four. By Cauchy–Schwarz
on multiplicities their $D$ families have union size at least
$$
            \frac{280^2}{280+2(16\cdot21-12t)} .
$$
At least $\max(0,7-2t)$ of the roots are outside. The sum
exceeds 89 for $t=0,1,2$, and the fraction alone does for
$t\ge3$.

## Finishing the count

At $331$ the bracket in (2) is at least $32-4c_3$.
For two such members choose one with smaller $c_3$.
Then $734(32-4c_3)>2(6514-1080c_3)$ for $0\le c_3\le5$.

With just one $331$ and up to three $421$ members the
same savings cover $6514-1080c_3+3\cdot2674$ for $c_3\le4$.
At $c_3=5$ it suffices if each $421$ costs at most 2434.
Otherwise some $421$ has $c_3=0,c_2\le1$ in its own counts.
Use (2) there instead.

Indeed at $421$ the bracket is
$32-4c_2-6c_3-r\ge27-3c_2-5c_3$.
For $c_3=0,c_2\le1$ this gives the claimed saving, and in
general
$$
      734(27-3c_2-5c_3)\ge
       6\left(2674-240\binom{c_2}2-960c_3\right)
$$
for all nonnegative $c_2+c_3\le5$. The difference increases
with $c_3$ and is positive for each $c_2=0,\ldots,5$ at
$c_3=0$. If only $421$ members are large, apply this at
one of maximum excess bound, covering all six possible charges.
This contradicts the necessary 146 units and proves the theorem.
