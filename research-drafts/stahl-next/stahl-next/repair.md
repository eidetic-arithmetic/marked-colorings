# Transferring exceptions before erasing a mark

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Ordered repair

Take intersecting classes of sets of one size on any ground. Fix
a point $x$ carrying a positive integer mark. Removing one mark
decreases the demand by one on all sets through $x$ and leaves it
unchanged elsewhere. We want to do this and delete a class $F$
without increasing any individual loss.

Call members of $F$ missing $x$ exceptions. Keep the list of
exceptions which would actually suffer more loss on deletion.
Process other colors in any order, using each at most once. For a
color $c$ the following is a sufficient condition for taking a step.

* Every current exception absent from $c$ meets all members of $c$
  off $x$.

Give $c$ all these absent exceptions, erase them from the list, and
drop from $c$ every member through $x$ disjoint from an addition.
If the list empties we can delete $F$ and the mark.

Indeed the additions intersect each other inside $F$ and keep the
class intersecting by the test. No set dropped from $c$ belongs
to $F$. Moreover **no dropped set belongs to any earlier processed
color**. It is disjoint from the exception which caused its deletion,
and the earlier colors already contained every exception still on
the list. Thus the dropped sets are disjoint as lists of sites,
even when the added exceptions meet in many points. Each site
through $x$ loses at most one membership in total, as permitted
by the mark. This proves the assertion. As in the
[shared-pair argument](layers.md#erasing-a-mark-without-increasing-any-loss),
all existing individual losses are allowed.

### Keeping the surviving exceptions

We can instead **keep the mark** and replace $F$ by the family
of the final survivors together with all sets through $x$
meeting every survivor. This preserves the cover even if some
exceptions survive. Indeed every processed color originally
contained every final survivor, so all its drops meet them all.
The replacement thus pays each drop as well as retaining every
original member through $x$. The drops are distinct and outside
the old $F$. This leaves all unprocessed classes other than
$F$ unchanged.

## One exception

In a cover with no losses, suppose $F$ has just one exception $E$.
Write $P(S)$ for all names at $S$. If deletion and repair are
impossible, $E$ must be tight and, for every $v\in E$,
$$
 P(E-v+x)\subseteq P(E).
$$
Indeed an extra color in the left palette can take $E$. Its members
missing $x$ meet $E-v+x$ and hence $E$. Consequently for demand
$d+e(S)$ with additive marks,
$$ e_x\le\min_{v\in E} e_v. $$
For equality at $v$, the two palettes coincide, including all
memberships. In particular a single exception at a marked center
requires at least $k+1$ marked points at uniformity $k$.

## Exceptions through a common trace

If every exception is $R+v$ with fixed $(k-1)$-set $R$ missing $x$,
process the colors at $R+x$ other than $F$. Each is eligible for
every remaining exception. The only possible survivors are tight
$R+v$ with $P(R+x)\subseteq P(R+v)$, provided $R+x$ belongs
to $F$ or using all colors there if it does not. In particular
every survivor has $e_v\ge e_x$. This construction may always
be used as a deletion allowing one loss on each survivor.
If there is just one survivor we can still use a color at
$(R+v)-u+x$ outside the survivor's palette, for example if some
$u\in R$ has $e_u<e_x$. That color was not processed previously,
as all previous colors already serve the survivor.

These are local sufficient rules. With several exceptions through
a smaller common trace, eligibility at one exception can fail at
another, and a successful ordering requires more information.
