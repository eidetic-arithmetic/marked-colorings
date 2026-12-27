# Putting ordinary centers back on the ground

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In the [first improvement problem below 27](two-loss.md#theorem),
at most $n-10$ colors are Hilton–Milner classes centered at ordinary
points. Thus after removing them the remaining order is **10 through
15 without marks or 10 through 14 with a unit mark**. The upper ends
are from the [layer count](pair-layers.md#result). Either formulation,
with or without acceptance constraints, gives the same reduction.

We can stop the deletions at nine even if more ordinary centers
are available. In fact the proof deals with arbitrary sets of
centers. Its main tool is to keep the payments needed when one
point is put back, even when the restriction itself is far from
maximal.

## What an exception requires

Remove any $o$ ordinary Hilton–Milner centers and their classes,
leaving $m\ge8$ points $U$. The original loss $D\le26$ avoids every
removed center. Write $P$ for the original palettes and $d(S)=1+e(S)$.
Let $B_y$ be the exception of the removed color at $y$. Call it
internal when $B_y\subset U$. Denote the numbers of internal and
external exceptions by $q$ and $a$ respectively.

* The internal exceptions are **distinct**. Take an ordinary
  $v\in B_y$. At $B_y-v+y$ the demand is unchanged and the loss is
  zero. By [palette inclusion](center-loss.md#a-forced-loss-at-each-neighbor)
  we have $P(B_y-v+y)=P(B_y)$ of size $d(B_y)$. A second removed
  class having this exception is absent from $B_y-v+y$.
* Thus the remaining actual classes pay exactly $d(B_y)-1$ on each
  internal exception. Their total loss on $U$ is $D'=D+q$.
* For every triple $T\subset U$ disjoint from $B_y$, the site
  $y+T$ needs all $d(T)$ payments. Its own class is absent. Any
  remaining class paying there has **every** member of its restriction
  meeting $T$. Each missing payment from these classes requires a
  different external exception at $y+T$. Over all $y$ the sum of
  these missing payments is at most $a$.

Call $y$ fully supplied if all these payments are available from
the remaining classes. At least $q-a$ internal exceptions have
fully supplied centers. Also, if an internal exception does not,
some center with external exception is fully supplied. Follow a
missing payment from $y$ to a center $z$ with $B_z=y+T$, and continue
if needed. Each reached center has only one possible predecessor,
determined by its exception. The starting center has none, so no
cycle can occur. The last center needs the disjoint-triple test
on a complement of size at least $m-3$ in $U$.

## Eight points

If we reach eight, the complementary pairs require at least 35
losses. Since $n\le17$, this forces $q=o=9$, $D=26$ and $a=0$.
There are $1+w$ remaining colors, where $w$ is the total mark
mass. Each takes exactly one member of every complementary pair,
with no excess.

For each triple $T$ let $p(T)$ be the set of remaining colors
meeting it in every restricted member. Such colors contain every
core extension of $T$, by the complementary pairs. Disjoint triples
therefore have disjoint palettes $p$. For $C_y=U\setminus B_y$,
every triple in $C_y$ has $|p(T)|\ge d(T)$. With one mark, every
triple containing it has $|p(T)|\ge1$ even outside these lists,
since the class at $y$ can pay at most one on $y+T$.

Suppose $|C_y\cap C_z|\le2$. Choose disjoint triples inside them,
retaining the mark if in their union. This already requires more
colors than available unless there is a mark and it lies outside
both sets. In that case the two four-sets intersect, since there
are just seven ordinary points. Two intersecting ordinary triples
with nonempty palettes have the same singleton palette. Indeed a
marked triple avoids both, requiring one of the two colors. Thus
all triples in the two four-sets have the same color, impossible
on the disjoint pair.

Consequently these nine distinct four-sets meet pairwise in at
least three points. Such a collection has size at most five.
In general either all sets share a triple or all lie inside five
points. For two sets $R+b,R+c$ with common triple $R$, any set
missing a point of $R$ contains $b,c$ and two points of $R$.
Its presence also confines every set containing $R$ to the union
of the first two. This excludes eight, and hence at nine we need
only deal with the case in which every ordinary center was removed.

## Nine points with no marks

Here there are two remaining classes. By the
[nine-point theorem](marked-nine.md#theorem),
$$
 30\le D'\le26+q,\qquad 4\le q\le8,\qquad a\le8-q .
$$
These inequalities also apply with one mark.

The following two tests use only the restricted members, without
enlarging the classes. Say a triple has a label if every member
of the indicated color meets it. In each test all indicated triples
must be labeled.

1. For all triples of a six-set, with arbitrary choice of label
   at each triple, $D'\ge33$.
2. For all triples in either of two five-sets, require opposite
   labels on disjoint triples and leave the two complementary
   four-sets unserved. Write $d$ for the distance between the
   five-sets, the number of points in one but not the other.
   The lower bounds are as follows. An exemption drops the
   requirement on one triple of the second set only.

| $d$ | Exemptions | Assignments up to color swap | Lower bound |
|---|---|---|---|
| 1 | 0 | 512 | 32 |
| 2 | 0 | 2 | 35 |
| 3 | 0 | 1 | 35 |
| 4 | 0 | 1 | 35 |
| 2 | 1 | 38 | 35 |
| 4 | 1 | 10 | 35 |

[return_nine.cpp](return_nine.cpp) enumerates the binary labelings
with one label fixed, including $2^{19}$ in the first test. A label
is forbidden on every four-set disjoint from its triple. Charge one
loss per empty list, and use [two-color list deletion](eleven.md#finishing-with-two-unrestricted-colors)
on the other lists. The tests for two five-sets apply to two
internal exceptions with fully supplied centers by choosing labels
used on the corresponding $y+T$. Indeed disjoint triples cannot
both lie in a single five-set, so their chosen sites use distinct
centers. A triple belonging to both lists can be taken from either.

If $D'\le32$, every internal exception has a fully supplied center.
Otherwise following a missing payment gives the six-set test.
The second test now gives $D'\ge32$, so $q\ge6$, and every two
internal exceptions meet in at least three points. By the description
in the eight-point argument, six such sets on nine points must
be all six extensions of one triple. The union of the triple lists
in their complements then contains every triple of a six-set.
This contradicts $D'\le32$.

Thus $q\ge7$, $a\le1$, and at least six internal exceptions have
fully supplied centers. The same pair test and description give
exactly six of them, all extensions of one triple $R$. Take a
further internal exception $B$. If $B$ is disjoint from $R$, choose
one of the six disjoint from $B$. Otherwise choose one meeting $B$
in exactly two points. Their complements have distance four or two.
At most one triple in the complement of $B$ needs an exemption, so
the last two tests give $D'\ge35$, impossible.

## Nine points with a marked Hilton–Milner center

The remaining three colors must pay 182 units up to $D'$ losses.
Let $x$ be the mark. This section assumes one of the colors is
Hilton–Milner there with exception $A$, an ordinary four-set in $U$
by [the neighbor test](three-loss.md#what-survives-deletion).
There are four forced losses at $A-v+x$ and no other color can
occur on any of the five four-sets inside $A+x$.

Choose one internal exception $B$ of a fully supplied center if
$q>4$. If $q=4$, choose one needing at most one external payment,
which exists since $a\le4$. For the latter test exempt any one
triple outside $B$ in turn. We cannot have $B=A$. If $x\in B$,
then $|B\cap A|$ cannot be three by the five-set exclusion, or
one by the palette equality at $B-v+y$ for the sole common
point $v$. The marked class would be present at $B$ and absent
from this neighbor. Thus six positions of $B$ remain up to
permutations.

Lower the demand at $B$ by one. Actual payments there are unchanged.
After charging the four forced losses and subtracting the known
class, the other two colors face 124 units with budget at most
$26+q-1-4$, hence 29 for the full test and 25 with an exemption.
For each required triple $T$ the known class contributes if and
only if $x\in T$ and $T\cap A\ne\varnothing$. Assign the remaining
one or two payments to the two colors in all possible ways,
up to their interchange. Forbid each assigned color at disjoint
core sites. Use the same list test, with adjacent copies of a site
for two remaining units. All 14,432 assignments fail.

## Nine points with three regular colors

**Preserving the triple payments.** For each remaining color add
all core extensions of each triple $T$ where that color serves a
required $y+T$ for an internal exception. This preserves intersection.
The triples meet all old restricted members. Two such triples for
the same center lie in a five-set, and for different centers they
intersect by the original coloring. Complete to maximal classes.

A completion in a star has actual size at most $56-\binom53=46$.
Indeed an original member off the star must use an exterior point,
so its trace excludes at least ten members. A Hilton–Milner completion
has a new transversal pair since the original class is regular.
Thus the [retained pair theorem](retained-pairs.md#theorem) bounds
the actual size by $51-4=47$. Every actual size is at most 51.

The three actual sizes must total at least $182-34=148$, so at
most one completion can be a star or Hilton–Milner class. If one
is, reserve it for last. The other two then pay at least 101 units
together. Otherwise select the first two completions greedily by
useful gain, breaking first-position ties by most members missing
$x$. In either case we may take a largest of the eligible first
choices, with this tie rule, of size $f\ge50$. The second then
pays at least $\lceil(148-f)/2\rceil\ge49$ further units.

Enumerate these two maximal regular families by the
[closed-link generator](eleven.md#all-large-nonstars) with cutoff 49,
above the zero-pair bound of 48. There are eleven types. Use
[transposition cells](eleven.md#placing-two-families) fixing the
mark and the first family, giving 21,151 pairs. Keep the third
actual color arbitrary. On the remaining positive support test if
it can supply enough sites for a total of $182-26-q$ payments by
[vertex cover](marked-ten.md#one-and-two-units). Enlarging the
first two can only help.

**Testing internal exceptions.** For each four-set $B$ separately
lower its demand by one as above, retaining the target of $182-26-q$
payments. If $B$ has a fully supplied center, each triple outside
$B$ must have $d(T)$ colors available. Count among the first two
the families all of whose members meet $T$. If at least two more
colors are needed reject $B$. If one is needed, restrict the third
color to sites meeting $T$. Apply the same vertex-cover test to
the remaining eligible support. These tests use the **same pair**
of completed families for all fully supplied centers, by the
simultaneous extension above.

| $q$ | Pairs before testing exceptions | Most possible distinct $B$ for one pair | Required |
|---|---|---|---|
| 4 | 0 | | |
| 5 | 14 | 0 | 2 |
| 6 | 31 | 2 | 4 |
| 7 | 92 | 4 | 6 |
| 8 | 266 | 4 | 8 |

The last column is $2q-8\le q-a$. This proves the result. The
marked checks are in [return_mark.cpp](return_mark.cpp). Run
`leancap-run bash replay-return.sh` in this folder for both weights.
