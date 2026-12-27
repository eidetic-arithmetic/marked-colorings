# Pooling several links before descending

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A triple with a two-color deficit

In any rank-five saving on $n\ge16$ points take **any three ordinary
points** as anchors. At each four-set $A$ off them pool the names on
the three extensions, counting distinct names. Keep all names occurring
on two or more extensions. For each remaining occurrence label it by
its unique anchor. For every (name, anchor) separately one may retain
**any intersecting subfamily** of its singly labelled four-sets.
Even with the best simultaneous choices, if $k_A$ names remain then
$$
 \sum_A (2+e(A)-k_A)_+\ge70.
$$
This works with the untrimmed classes. A four-set with no marks and
three different names, for example, can lose any one of them for free.
The [two-link argument](Link-Conflicts.md#theorem) uses equal-weight
anchors, matched slots and target $1+r+e(A)$. Here the extra demand
comes from taking out a third point. We account for all spare names
before computing the deficit.

## General theorem

Take any nonempty anchor set $H$, put $m=n-|H|\ge9$, and let $w$
be the residual weight off $H$. Choose $1\le d\le4$ and put
$$
 s=1+2d-|H|-e(H).
$$
Suppose $s\ge1$. Permit the same pooling rule over all anchors. For
$j=1,2$ with $j\le s$, also allow $s-j$ fresh names, each serving
any intersecting family on the four-sets. Include them in $k_A$.
Then
$$
 \sum_A (d+e(A)-k_A)_+\ \ge\
 \begin{cases}
 R_4(m)&j=1,\\
 70&j=2 .
 \end{cases}
$$

Indeed if disjoint four-sets share a name then every anchor witnessing
it on one side must equal every witnessing anchor on the other, by
intersection of the original class. Thus both occurrences are single
and have the same label. This proves the rule and also shows that the
only conflicts within a pooled name are the disjointness edges inside
the separate single-anchor families.

The number of names including fresh ones equals
$m-8+2d+w-j$. Trim to demand, then perform $d-1$ steps of
[two-name descent](four.md#reduction). At intermediate demand $b+e(A)$
with $b\ge2$ the palette exceeds the maximum demand by at least
$m-8+b-j>0$. Each step lowers the list size by one, clipped at zero,
so deficits cannot increase. The final palette has $m-6+w-j$ names.
Apply [distance](distance.md#theorem) or [two savings](two-savings.md#theorem).
In particular for three ordinary anchors one may instead use $d=3$,
retain two additional arbitrary intersecting families and still require
70 deficits against $3+e(A)$. For two unequal weights zero and one
use $d=2,j=2$. Three unit anchors allow $d=3,j=1$.

## A test computed from individual classes

For every single-label block independently choose a random intersecting
subfamily. The laws may be different. Let $p_{Ac}$ be the retention
probability of a single occurrence, and let $b_A$ count names retained
deterministically outside these trials. Independent fresh names can
also be included as trials. Write
$$
 P_A(t)=\prod_c (1-p_{Ac}+p_{Ac}t),\qquad h_A=d+e(A)-b_A.
$$
Then for every such choice of laws
$$
 \sum_A\sum_{0\le i<h_A}(h_A-i)[t^i]P_A(t)
 \ \ge\ \begin{cases} R_4(m)&j=1,\\70&j=2.\end{cases}
$$
At a fixed site the trials are independent because each single name
uses exactly one block. Take expectations in the theorem. No
independence between sites is needed.

For instance, give each four-set in a block an independent exponential
clock with arbitrary positive rate $\lambda_A$. Keep it if its clock
beats all disjoint neighbors. Then
$p_{Ac}=\lambda_A/(\lambda_A+\sum_{D\sim A}\lambda_D)$ by integration
of the exponential density against all neighbor survival probabilities.
Alternatively choose a random point of the block's union with any
distribution and keep its star. One may choose independently between
these methods block by block. The first keeps every isolated occurrence.
The second can keep most of a concentrated family even with numerous
disjoint neighbors.

## What the test still needs

These are necessary inequalities across all remaining orders. The
pool can itself be short, even before restricting to intersecting
subfamilies. On unmarked four-sets with single-demand trimming and
three ordinary anchors this happens exactly when the three extensions
are monochromatic. A route using that trimming must control the
number of such four-sets together with the losses on all other sites.
A bound on conflicts alone cannot do this. No order exclusion follows
here.

## A simultaneous barrier with full coverage

For every $n\ge16$ and every weighting admitting three ordinary
points, there is a full exact-demand coloring with **one name more
than a saving** such that every ordinary anchor triple costs at least
$$
 L(m)=\binom{m-2}3,\qquad m=n-3,
$$
even with optimal pooling. Thus the minimum over triples is at least
165 throughout the interval. Moreover for every $Z$ of size at least
five the number of names appearing anywhere inside $Z$ is at most
$|Z|-4+e(Z)$. This is three below the
[complementary restriction ceiling](Link-Packing.md#where-full-coverage-intervenes)
for a first failure on its applicable range.

Order the points. Give each of the first $n-9$ points its own
base name and the final nine a single common base name. A site uses
the base name of its least point, together with private weight names
at each of its points. This uses $n-8+W$ names. Two sites using
the final name intersect inside nine points. Within $Z$ only points
other than its last four can be least, proving the claimed ceiling.

Fix three ordinary anchors in order. At every off-anchor four-set
$A$ the weight names supply exactly $e(A)$ and never conflict.
We therefore need two retained base names. An anchor's private base
name can be retained only on an intersecting family of four-sets,
at most $\binom{u-1}3$ on any $u\ge8$ ground by Erdős–Ko–Rado.
This applies even if we restrict attention to an arbitrary subset
of the sites on that ground.

* If the first point is not an anchor, every four-set through it
  has three equal base names. This costs $\binom{m-1}3$.
* If the first point is an anchor and the next two points are
  not, consider all four-sets meeting those next two points.
  The other anchors give identical base names. Avoiding a loss
  requires retaining the first anchor's name. These sites hence
  cost at least
  $\binom m4-\binom{m-2}4-\binom{m-1}3=\binom{m-2}3$.
* Otherwise the first two anchors occur among the first three
  points. Avoid the possible intervening nonanchor. On the
  remaining $u\ge m-1$ off-anchor points the first two anchors
  always give their own distinct private base names. The third
  extension supplies at most one further base name. The loss is
  at least
  $\binom u4-2\binom{u-1}3=(u-8)\binom{u-1}3/4\ge L(m)$
  since $u\ge12$.

The middle case is why separate bounds on monochromatic extensions
and single-anchor conflicts miss an obstruction. There are already
two names at every indicated site. The same one is indispensable
at all of them.

### Stability under changing memberships

Take any other palette system with the same weights on these points,
identifying names by any injection into a common alphabet. For a
fixed triple, let $b$ count **added** memberships on sites meeting
the triple in exactly one point, relative to the ordered example.
Every pooled solution in the new system restricts to an intersecting
choice among old occurrences by removing retained names with no old
witness at that four-set. Each removal needs a distinct added
membership. Therefore the new loss is at least $L(m)-b$.
It is immaterial whether a name becomes singly or multiply
witnessed, since the retained families themselves remain intersecting.

Consequently a triple with at most 69 losses needs at least
$L(m)-69$ additions there relative to **every** ordering and name
identification. Deleting the last base color gives the exact saving
budget and preserves the lower bound and the complementary ceilings,
but leaves 126 sites one payment short. The full example has star
classes and one extra name. Neither example is a first failure.

### Scope of the obstruction

Full coverage and the complementary ceilings together do not force
a cheap triple. Any positive proof has to use further hypotheses,
such as the saving budget in conjunction with coverage or the
nonstar condition. There is also a distinction between trimming
and enlarging: a lower bound for one trimming alone does not
exclude a cheap triple after adding memberships. The stability
bound quantifies that distinction.

### What the nonstar hypothesis forces

Put the three chosen anchors first in the reference order and compare
with any full exact trimming of a cover by nonstar classes. Match each
of their private base names to any distinct actual name (or leave it
unmatched). For each anchor $a$, some member $E_a$ of the corresponding
original class misses $a$. If unmatched use any five-set missing $a$.
On every $A+a$ with $A$ off the anchors and disjoint from $E_a$, that
base name is unavailable. The lists have equal cardinalities, so at
least one new membership occurs. This gives
$$
 b\ge\sum_{a\in H}\binom{m-|E_a\setminus H|}4
 \ge 3\binom{m-5}4 .
$$
The witnesses need not survive trimming. The counted sites are
distinct, even when several witnesses coincide.

For this order all three base names are private on the restricted
domain. Their combined retention is at most $3\binom{m-1}3$,
so the stability argument also gives the necessary threshold
$b\ge 2\binom m4-3\binom{m-1}3-69$ for a cheap triple.
At $m=13$ the nonstar count is 210 versus a necessary 701.
At $m=24$ the counts are 11628 versus 15870.
These estimates separate two tasks: producing enough changed
memberships, and retaining them simultaneously as intersecting
families. The witness count alone does not certify either threshold.
