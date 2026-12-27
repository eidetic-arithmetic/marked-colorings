# A unit Hilton–Milner center at six marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) with
weights **$3,1^5$**, there is a saving with the same weights
in which a unit centers a Hilton–Milner class. Thus in the
[assignment test](triple-units.md#result) we can require
$k=1$, $f\le1$. The alternative with at least three units
assigned four-sets can be discarded.

Indeed the order is at least 17. We prove the following
statement at every $n\ge17$ for a minimum-mass saving with
these weights. Suppose three units $I=\{a,b,c\}$ have
classes $F_i$ with all their exceptions through respective
four-sets $Q_i$ off $i$. **At least one four-set consists
entirely of marks.** By
[keeping just the surviving exceptions](repair.md#keeping-the-surviving-exceptions)
this gives a unit Hilton–Milner center, since just one further
marked leaf is possible, and no survivors would allow erasure.

Suppose each four-set contains an originally ordinary point.
We have proved the following exclusions.

* [Three different four-sets](distinct-traces.md#result)
  are impossible, as are [three equal ones](equal-traces.md#result).
* Take $Q_a=Q_b=Q$ different from $Q_c=R$. Write $T$ for the
  three remaining marks. If $Q$ contains all of $T$ use
  [the bound at one special point](equal-traces.md#all-three-retained-marks-in-the-four-set).
  If $Q$ avoids $T$ use
  [transfer with internal centers](internal-units.md#result).

It remains to treat $Q$ with one or two points in $T$.

## Keeping the third trace short

Start with maximal classes. At $c$ keep just the survivors
of [ordered repair](repair.md#exceptions-through-a-common-trace).
There are at least two marked leaves, with
$$
       L(R+c)\subseteq L(R+y)\quad\text{for each surviving leaf }y,
$$
where $L$ denotes the full palettes. As in
[simultaneous minimization](distinct-traces.md#preserving-three-classes-while-transferring-exceptions),
neither $F_a$ nor $F_b$ can serve $R+c$ off its own center.
Thus this operation preserves their four-set conditions
and full pairs. In detail, any of these classes used in the
repair has its center in $R$, gains only sites through that
center and can drop only sites missing it. The displayed
inclusion and equality for unit leaves persist, since drops
miss $R$ and additions go only to other extensions of $R$.

Erase all three classes and their units. Allow every loss on
an extension of $Q$. For $i=a,b$ a surviving exception $R+i$
is paid for by the unit at $i$. Indeed $F_i$ misses $R+c$
when $i\notin R$, so also misses $R+i$ by equal weights.
In this case $Q$ and $R$ must be disjoint since $F_i$ has
all its full pairs. Thus $R$ cannot contain all three of $T$,
as both $a,b$ would have to be surviving leaves while $Q$ meets
$T$ and hence $R$.

The only possible additional losses are at $R+y$ for a
surviving $y\in T$. If $R$ misses $T$, the choice at $R+c$
occurs at every such extension and opposite sites containing
$c$ have a spare name, provided they are not extensions of
$Q$. Indeed $F_c$ misses every such opposite site, and the
other erased classes can serve only through their centers
there.

If $R=B+s$ with an ordinary triple $B$ and $s\in T$, each
such additional loss is at a double-mark site on $B$. In
that case the remaining names at $B+c+s$ include at least
$w_s+1$ names, all disjoint from the ordinary names off $B$.
The size follows since the anchor had no selected class off
its center, and disjointness follows from the inclusion above.
We will call this the **anchor at $B$**. Finally if $R$ has
two points of $T$ only a single site with all marks can lose
one further name.

## Comparison rules

Use $m=n-3$, $p=m-8$, with $W$ the sum of the weights $w_s$
on $T$. The remaining palette has size $p+2+W$. Use the
[three-mark notation](three-marks.md#what-is-needed-from-the-marked-sites)
$P(A),V_s(X),K_s(D)$. An intact $K_s(D)$ means the demand
with ordinary part $D$ and marked part $T-s$ is met.
Then $|K_s(D)|\le p+1+w_s$, and for an opposite four-set
$X$ the list contains both $P(D)$ and $V_s(X)$, the latter
disjoint from $P(X)$. Recall three consequences.

1. At equal ordinary lists on $X,D$, one intact comparison
   gives common size at most $p$. In particular an anchor at
   $D$ gives this bound if some triple of $X$ avoiding $c$
   has the anchor index intact. Its list contains the common
   ordinary list and all the disjoint anchor names.
2. At a tight pair $X,Y$ with common $p$-list, a full column
   $V_s(X)$ is determined by that list and any intact
   $K_s$ on a triple of $Y$. Thus we can compare columns
   which are determined in both directions.
3. Suppose two disjoint triples $A,B$ have an equal list
   $D$ of size $p+1$. At a tight extension $X,Y$ the common
   list omits one name $d$ of $D$. An intact $K_s(A)$ forces
   $d$ into $V_s(Y)$ when full, and the same holds with the
   sides exchanged. A loss of one on the double-mark site
   also suffices if there is an extra name in $V_s(Y)$.
   For the signs we need only that two opposite signs on
   tight extensions are impossible.

Losses on sites with all marks total at most three. They are
at most two per ordinary pair unless concentrated on a single
pair, in which case use [the single-pair argument](equal-traces.md#up-to-two-retained-marks-in-the-four-set).
Thus the [ordinary bounds](three-compensated.md#bounds-on-ordinary-names)
and [one-symbol proof](three-marks.md#one-extra-symbol) apply
once these comparisons have been verified.

### A repeated trace with two retained marks

Let $Q=P_0\cup(T-t)$ where $P_0$ is an ordinary pair. Omit
$K_t$ at all triples containing $P_0$. There are at most two
losses at the site $P_0\cup T$. If $R$ has zero or two retained
marks, the [compensated comparisons](three-compensated.md#comparing-opposite-sites)
apply using the two indices other than $t$. For a shortfall at
$R+y$, compare the opposite four-set using one of these two
indices different from $y$. Both indices have all double-mark
comparisons available, so they also force different indices
in rule 3.

Now take $R=B+s$. All single-mark columns are intact, and
each index has an intact comparison on some triple of every
four-set. Indeed at most two triples of the four-set contain
$P_0$, and $B$ accounts for at most one further triple.
Use the full vector comparison at tight pairs. The vectors
differ by the original count outside their common list.
For rule 1 a triple with no intact index must be $B$ and
must contain $P_0$. The anchor works since the opposite
four-set misses $P_0$ and we can take a triple avoiding $c$.

For rule 3 at least one of the two disjoint triples has two
intact indices, since only $B$ can lose more than one. Thus
different indices are forced unless $B$ loses all three.
In that event every pair of triples requiring a sign check
uses $B$, since any two others have at least two intact
indices each. Opposite $B$ all indices are intact. Thus
$d$ occurs in all three columns on the side of $B$, and in
none on the other side. In the order comparing vectors,
first prefer a vector avoiding $P(B)$ throughout. This gives
a constant sign as required.

### A repeated trace with one retained mark

Let $Q=A+t$ with $A$ an ordinary triple. Omit $V_t$ at all
four-sets containing $A$ and the two $K$ columns at $A$
other than $t$. If $R$ has zero or two retained marks, use
[the compensated comparisons](three-compensated.md#comparing-opposite-sites).
As in [the internal-center case](internal-units.md#when-the-third-trace-meets-a-retained-mark),
each four-set has a triple different from $A$, so the proof
does not require the special triple to avoid the erased centers.

Let $R=B+s$. The potential further double-mark losses are
at $B$, in positions other than $s$. Each four-set has a
triple different from both $A,B$. Thus compare just the two
full columns other than $t$, determined by rule 2. They
cannot both agree across a tight pair, since the two on
one side and the full $t$ column on the other would be
pairwise disjoint, needing $W+3$ names. At least one side
avoids containing $A$, so this last full column is available.

For rule 1 use an index other than $t$ at any triple
different from $A,B$. At $A$ use $t$ if intact, since the
opposite four-set avoids $A$. At $B\ne A$ with $s\ne t$
we can already use the intact $s$ at $B$ itself. Otherwise,
if $B$ suffers a further loss, use the anchor there. On
the opposite four-set take a triple avoiding $c$. Its $K_s$
is intact since either $s=t$, when this index is intact
everywhere, or $A=B$, when the four-set misses both.

For rule 3, if neither triple is $A$ or $B$, different
indices are forced. When $A=B$ and there is no intact
index there, every extension requiring a sign check uses
this triple. On its side both compared columns use $d$,
since the opposite triple is intact. The other side avoids
$d$ in both. Prefer a vector avoiding $P(A)$ in the compared
columns to orient every such extension the same way.

If one triple is $A$ or $B$ and the other is outside these
two, use any intact index at the affected triple giving a
full opposite column, then a different index from the two
reliable columns in the other direction. The only issue
is $B\ne A$ with just $t=s$ intact at $B$ and an opposite
four-set containing $A$. The anchor at $B$ would require
$c$ in the opposite triple, since its $K_t$ is intact and
the list has size $p+1$. Thus the opposite four-set contains
$c$. In either index $u\ne t$ where the double-mark site at
$B$ fell short, that opposite column gains a name because
$F_c$ missed it and the other two classes have no exceptions
there. Indeed for that four-set $X$ the site $X+u$ misses
the exception at $B$ and does not use $t$. Of its original
$1+w_u+|X\cap I|$ required names at most $|X\cap I|-1$ were
erased. All remaining names there avoid $P(X)$ by disjointness.
Thus rule 3 applies in that index as well.

Finally when the triples are $A,B$ distinct and disjoint,
use $t$ at $A$ and $s$ at $B$ if $t\ne s$. If $t=s$ use
$t$ at $A$ and either other index at $B$. If that index
has a loss, the same anchor argument puts $c$ in $A$ and
supplies the extra name. This finishes the sign check and
the proof.

## Orders

For mass eight apply the [assignment calculation](triple-units.md#replay)
to a saving with the unit Hilton–Milner center. It gives
$n\ge20-f$ with $0\le f\le1$. In particular **order 19
requires both assignments**. A triple mark can now occur
only at mass seven on 18–26 points or mass eight on 19–30
points, since [mass nine is excluded](seven-three.md#result).

Together with the [bound on the largest mark](paid-centers.md#result)
this makes $\chi_{11}(KG(n,5))=3n-8$ sufficient at both
16 and 17 as part of the [joint test](five.md#theorems).
Indeed add stars to complete each weight to two.
