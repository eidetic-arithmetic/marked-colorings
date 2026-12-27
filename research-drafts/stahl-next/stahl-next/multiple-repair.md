# Transferring several copies of the same extension

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A counting rule

Suppose we erase classes of a cover by intersecting families,
one per unit removed at its designated center. At a site $D$
each erased unit in $D$ pays for its class's membership if
present, leaving that unit free otherwise. Consider a group
of these erased classes with a common trace $Q$ off all their
centers, namely a $(k-1)$-set such that all their exceptions
extend $Q$. Write $r_i$ for their multiplicities at $i$ and
$I$ for a set containing the centers and disjoint from $Q$.

Suppose all classes of the group serve $Q+i$ for every
$i\in I$. Take a list of distinct surviving names of two kinds.

1. First take names present at **every** $Q+i$ with $i\in I$.
2. Then take extra names, attaching to each a nonempty subset
   $J\subseteq I$ such that the name serves some site contained
   in $Q\cup J$. Require that point $i$ occur in at most $r_i$
   attachments.

After the erasure process the list in order. Give each name
all extensions of $Q$ that are still below their target
and lack that name. Drop its old uses disjoint from any
addition. The extensions meet one another, assuming $k\ge2$.
Every extension reaches at least the smaller of its target
and the length of the list.

Assume the initial deficit against target at each extension,
after erasure but before processing, is at most the number
of classes of this group erased there. **At every site $D$
the free units of this group in $D$ suffice for all drops.**

Indeed a drop at $D$ requires $D$ to miss $Q$.

* If $D$ misses some point of $I$, none of the first names
  can drop $D$. An extra name dropping $D$ has its attachment
  meeting $D$. All $r_i$ units at each such $i\in D$ are
  free, since their classes contained an extension disjoint
  from $D$. The attachment counts pay for all drops.
* If $D$ contains $I$, let $Q+t$ be an addition causing the
  last drop there. **Every name dropped at $D$ was originally
  absent from $Q+t$**. Indeed each such name originally served
  $D$, disjoint from this particular $Q+t$, regardless of
  which addition caused an earlier drop. Each earlier name was
  therefore added there, since the site still fell short at
  the last step. So the number of drops is at most the initial
  deficit there. The erased classes counted in the hypothesis
  all missed $D$ and have their centers in it.

This is the multiplicity version of [ordered repair](repair.md#ordered-repair).
Several groups may use the rule in parallel if their lists are
disjoint and no drop is made at another affected extension.
The payments belong to distinct erased units even at a common
center. Elsewhere one still has to account for any exceptional
memberships erased by classes outside the groups.

## Three fully paid doubles

On five-sets at $n\ge17$ with three double marks $I$ and three
unit marks $T$, consider a minimum-mass saving with maximal
classes. It is impossible that **each double centers two
classes with four common points of the exceptions**. The
two traces at one center may differ.

Select these six classes. They are distinct across centers
because a maximal class with trace $Q$ at $i$ contains every
site through $i$ meeting $Q$, and cannot satisfy the exception
condition at a different center. For each trace $Q$ of such a
class, [ordered repair](repair.md#exceptions-through-a-common-trace)
leaves at least two survivors. With just one, exchanging a
point of weight below two would finish. Only the other two
doubles can be leaves, so $Q$ avoids $I$. The three sites
$Q+i$ for $i\in I$ have the same tight palette $L_Q$ of size
$3+s$ where $s=|Q\cap T|$.

Distinct traces $Q,R$ are disjoint. Otherwise the class at
$i$ with trace $R$ serves $Q+i$, hence also the other two
extensions by doubles, forcing $R=Q$. The palettes $L_Q,L_R$
are therefore disjoint too, by comparing different double
extensions.

### Choosing the extra names

Erase all six classes with their units. Group by trace and
write $r=\sum r_i$ for each group size. Thus $r_i\le2$ and
$r\le3+s$. Take all $3+s-r$ remaining names of $L_Q$ first.
Use the following attachments for extra names.

| $r$ | Attachments |
|---|---|
| 1 or 2 | None |
| 3 | One pair of represented centers |
| 4 | Pair the four copies into two pairs of distinct centers |
| 5 | Twice the pair with multiplicities two |
| 6 | The three edges on $I$ |

For each pair $i,j$ select a name outside $L_Q$ at
$Q-v+i+j$, with $v$ ordinary in $Q$. There is such a $v$
since $s\le3$. There are at least two choices by demand
$5+s$. None belongs to another $L_R$, by disjointness from
$R$ extended by the third double. This avoids every erased
name. At most two choices are needed across all groups
unless $r=6$. In that case the two classes at the third
double miss the selecting site as well, so there are at
least four choices outside $L_Q$ on each edge. We can
therefore take distinct names throughout.

### The remaining losses

All deficits after erasure are on extensions of the group
traces. A deficit on an extension of $Q$ comes only from
its own group, since every other center membership has its
own unit and distinct traces are disjoint. No drop for $Q$
can affect an extension of $R$. A drop needs a point of
$I$, and all names at $R+i$ are in $L_R$. Thus the counting
rule applies with target the residual demand.

* At $r=1$ the list has size $2+s$, sufficient everywhere.
* At $2\le r\le4$ the list has size $1+s$. At most one
  loss remains at each $Q+t$, $t\in T\setminus Q$.
  For $s=0,1$ these all have the same lower trace. For
  $s=2$ there is just one top site, and for $s=3$ no loss.
  If all groups are of size at most four there are at most
  three nonsingleton groups. Use the
  [three-trace price](three-traces.md#theorem).
* At $r=5,6$ the list has size $s$, with $s\ge2$.
  Other groups cause no losses. For $s=3$ use the star case
  of the same theorem, since the only possible losses are
  one each at top pairs containing the ordinary point of $Q$.
  For $s=2$ allow all sites with marked part $Q\cap T$ to
  be missing and two losses at the single top pair $Q-T$.
  This is the [one-pair argument](equal-traces.md#up-to-two-retained-marks-in-the-four-set),
  using the other two columns in the
  [thin comparison](thin-three.md#comparing-just-one-column).

In each case $m=n-3\ge14$ ordinary points remain and the
palette is one short of the price. This proves the exclusion.
