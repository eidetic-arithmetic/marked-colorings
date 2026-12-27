# Three different four-sets among six marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Take a minimum-mass saving for $1+e(S)$ at $n\ge16$ with
six positive weights, **at most one greater than one**. Choose
three distinct unit marks $I$. At each $i\in I$ suppose a
class $F_i$ has all its members off $i$ through a four-set
$Q_i$ missing $i$, with at least one originally ordinary point
in $Q_i$. Then **two of the four-sets coincide**.

In particular consider the weights $3,1^5$ in a
[minimum-mass first failure](triple-units.md#result).
If there is no saving of the same weights with a unit
Hilton–Milner center, at least three units have assigned classes
with four common points in their exceptions. Any such assignment
uses at most **two distinct four-sets**.
Indeed an entirely marked four-set would leave only one possible
leaf after [ordered repair](repair.md#exceptions-through-a-common-trace).
[Keeping that exception](repair.md#keeping-the-surviving-exceptions)
gives a Hilton–Milner center. If no exception survives the unit
can be erased.

## Preserving three classes while transferring exceptions

Assume the $Q_i$ are distinct. Write $T$ for the three marks
outside $I$. Keep each selected class containing all sites
through $i$ meeting $Q_i$, as follows by starting with maximal
classes. The classes are distinct by these full pairs. Among
all savings of these weights satisfying these conditions and
the exception conditions for the prescribed $Q_i$, minimize
the sum of the three exception counts. We allow classes that
are not maximal. Use $L(S)$ for full palettes and write
$A_i=Q_i+i$.

First, for every $i$ the
[ordered repair](repair.md#exceptions-through-a-common-trace)
leaves at least two surviving exceptions $Q_i+t$. Indeed
zero or one would allow deletion, using the ordinary point of
$Q_i$ in the last repair. The leaves $t$ are marked, each site
is tight and $L(A_i)\subseteq L(Q_i+t)$.

**No other selected class serves $A_i$ off its own center.**
If $F_j$ did, its $Q_j$ would be contained in $A_i$ and in
one of the two surviving sites whose leaf differs from $j$.
This forces $Q_j=Q_i$.

Now [keep just the survivors](repair.md#keeping-the-surviving-exceptions)
in $F_i$. Any other selected class used for a transfer has its
center $j$ in $Q_i$. It gains only sites through $j$, and
any drops miss $j$. Thus all three conditions on exceptions
and full pairs persist. Minimality of the sum gives
$$
 F_i\text{ off }i=\{Q_i+t:t\in S_i\},\qquad
 |S_i|\ge2,\quad L(A_i)\subseteq L(Q_i+t)\quad(t\in S_i).
 \tag{1}
$$
All these exceptions are tight, with marked leaves. If a leaf
$t$ is a unit the palettes agree. In particular if $j\in I$
is a leaf of $i$, then
$$
                      F_j\notin L(Q_i+j),\qquad Q_i\cap Q_j=\varnothing.
 \tag{2}
$$
Indeed $F_j$ misses $A_i$ in this case, and contains every site
through $j$ meeting $Q_j$.

## Erasing the three classes

Erase their names and the three units. Write $w_s$ for the
remaining weights on $T$, $W$ for their sum. There are
$m=n-3\ge13$ ordinary points $U$ including $I$ and
$p+2+W$ remaining names, $p=m-8$.

An erased membership at a center uses its own unit. An erased
exception with leaf $j\in I$ uses the unit at $j$ instead,
available by (2). These payments never repeat at one site
since specifying the site and leaf determines the four-set.
Hence the **only** possible shortfalls are at
$$
                         Q_i+t,\qquad t\in S_i\cap T.           \tag{3}
$$
Every $A_i$ still has full residual demand since originally
it had no selected class off its center.

Use $P(D)$ for the names chosen on ordinary sites avoiding
$D\subseteq U$, choosing one per site. As in
[the three-mark proof](three-marks.md#what-is-needed-from-the-marked-sites)
let $V_s(X)$ be the full remaining palette on $X+s$ and
$K_s(D)$ the complement of the remaining palette on
$D\cup(T-s)$, for an ordinary four-set $X$ and triple $D$.
Call a column intact if the corresponding demand is met.
In particular
$$
 P(D)\subseteq K_s(D),\qquad V_s(X)\cap P(X)=\varnothing,
 \qquad V_s(X)\subseteq K_s(D)\quad(X\cap D=\varnothing).
 \tag{4}
$$
We record how (3) can affect these comparisons.

* A short $V_t(X)$ requires $Q_i=X$ with $t\in S_i$.
  In this case the choice on $X+i$ belongs to $V_t(X)$ by
  (1). Thus if $P(Y)=P(X)$ and $Y$ misses $X$, then **$i\in Y$**.
* A loss in $K_s(D)$ requires a four-set $Q_i=D+t$ with
  $t\in T-s$ and the other mark of $T-s$ in $S_i$. Call
  this an occurrence at $D$, even if an extra name covers
  the loss. The remaining palette on $D+t+i$ meets its full
  demand $w_t+1$ and is disjoint from $P(D)$ by (1), since it
  occurs inside the actual palette on $D\cup(T-s)$.
* Each $K_s(D)$ loses at most one unit of demand. Otherwise
  both possible four-sets $D+t,D+u$ with $\{t,u\}=T-s$
  give the same site, and one leaf, say $u$, has weight
  one. The palette at the anchor for $D+t$ would equal the
  site's palette. It cannot include the other class off its
  center, as shown above.
* At most three triples in all have occurrences. For any
  one index $s$ and any four-set, some triple in it has an
  intact $K_s$. At a triple with a single contributing
  four-set $D+t$, at least $K_t(D)$ is intact.

### Two disjoint four-sets

Suppose $X,Y$ have a common ordinary list $C$ of size at
least $p$. **No column at either four-set falls short.**
For suppose $V_t(X)$ falls short. Then $X=Q_i$, $i\in Y$
as above. Every $V_s(Y)$ has size at most $w_s+1$ by an
intact $K_s$ on a triple of $X$, since that list also contains
$C$.

For $s\ne t$, the erased class $F_i$ missed $Y+s$ since it
served $X+t$. To use this spare unit there must be either
an exception $Y+s$ with leaf $s$, or one with leaf $i$.
Indeed all other erased memberships are paid by units different
from $i$. The first possibility would give $Q_j=Y$ for some
$j\in I$, and $j\in X$ by (1) and the ordinary choice at
$Y+j$, exactly as at $X+i$.

This mutual containment is impossible. The site $A_j$ through
$i$ meets $Q_i$ at $j$, so $F_i$ serves it and by (1) serves
every $Q_j+v$ for $v\in S_j$. Both lists $S_i+i,S_j+j$ have
at least three points, all marked. The disjoint traces $X,Y$
contain at most three marked points together, at most two each.
Thus we can choose leaves from these two lists outside the
opposite traces and different from each other. Their sites
would be disjoint inside $F_i$.

So for **each** $s\ne t$ there must be a four-set
$Q_j=(Y-i)+s$ with leaf $i$. These use the two remaining
centers, so $Y-i$ misses all of $I$. But then $F_i$ misses
$Y+t$ as well, since at least one leaf in $S_i$ differs
from $t$ and $Y-i$ has no marks. Neither of the other classes
can have $Y+t$ as an exception. This gives an extra unit
in $V_t(Y)$, a contradiction.

It follows by (4) that $|C|=p$ and
$$
                 V_s(X)=K_s(D)\setminus C
               \quad(D\subset Y,\ K_s(D)\text{ intact}).       \tag{5}
$$
Thus fixing one side fixes the entire vector of marked palettes
on the other. The vectors differ. In fact they cannot agree
in even two columns, since those two columns on one side and
the third on the other would need $W+3$ different names
outside $C$ against $W+2$ available.

### A four-set opposite a triple

Suppose $X,D$ are disjoint with the same list $C$ of size
at least $p+1$. If there is an occurrence from $Q_j=D+s$,
the full column at $D+j$ in position $s$ avoids $C$. Every
triple of $X$ avoiding $j$ must have $K_s$ damaged. Indeed
an intact one has room for just $w_s$ names outside $C$.
Thus $j\in X$ and $K_s(X-j)$ is damaged. There can be only
one such center $j$ at $D$, since two would require four
distinct contributing four-sets, two at $D$ and one on
each of two different triples of $X$.

In this case $K_s(D)$ is intact, so $V_s(X)$ must fall short
by (4). This requires $Q_i=X$ and $i\in D$. The third class
has its occurrence at $X-j$. Now $D\cup(T-s)$ has an extra
unit of demand met. Indeed $F_i$ misses it by disjointness
from $X+s$, and neither other class has an exception there.
The four-set $D+s$ includes $s$, and the other contains
$X-j$. This extra unit offsets the shortfall, which is at
most one. By (4) this would give $|C|\le p$.

If there is no occurrence at $D$, all $K_s(D)$ are intact,
so all three $V_s(X)$ fall short. Again $Q_i=X$ and $i\in D$,
with $F_i$ serving all three sites. Some $D\cup(T-s)$ has
no erased exceptional membership, since the other two classes
can each hit at most one of these sites without an occurrence.
This gives the same extra unit and contradiction.

### Ordering the vectors

Call two disjoint four-sets with a common list of size $p$
a tight pair. Compare their vectors in a fixed total order,
pointing toward the greater. By (5) the sign stays fixed
when one side stays fixed. We need **at most one sign** among
tight extensions $X,Y$ of any two disjoint triples $A,B$ with
a common list $D$ of size $p+1$.

If $C=D-\{d\}$ is the common list at $X,Y$, every intact
$K_s(A)$ forces
$$
             V_s(Y)=(K_s(A)\setminus D)\cup\{d\}
$$
by (5), and likewise opposite $B$. Suppose both triples
have an intact column. Then their intact indices must both
be just the same single $s$, since different indices would
force $d$ at disjoint sites. No further column on either
side contains $d$. Hence for each $u\ne s$,
$$
             V_u(X)=K_u(B)\setminus D,\qquad
             V_u(Y)=K_u(A)\setminus D,
$$
by the bound of one lost unit. Thus lexicographic comparison
of the characteristic vectors gives a fixed sign, since
the only varying name $d$ occurs identically on both sides.

If **some triple $A$ has no intact column**, at least two
of the three classes contribute there. Hence there is at
most one such triple, and any pair of disjoint triples not
using it has a side with every column intact. Such a pair
has no tight extension by the preceding argument.

In this case choose the following two priorities before
lexicographic order, with $D=P(A)$ when it has size $p+1$.

1. Prefer a vector avoiding $D$ throughout.
2. Prefer a vector with every column contained in the
   corresponding $K_s(A)$.

If $P(A)$ has a different size, any order works. Otherwise,
for a tight extension with $X$ on the side of $A$, the
opposite triple $B$ has an intact index. Thus $X$ uses $d$.
If $Y$ uses it too, both use it in just one common column.
The second test then favors $Y$. Indeed $Y$ meets that test
by disjointness. If $X$ did too, both would have to use the
same $K_u(A)\setminus D$ in each of the two other columns,
which is impossible by the two-column disagreement after (5).
Thus the sign always points to $Y$.

## The remaining bounds

A shortfall on all three marks with an ordinary pair $R$ can
only come from $Q_i=R\cup(T-t)$ with leaf $t$. There are at
most three such units in total and at most two at one pair.
Indeed if all three occur at the same pair, it misses all
three centers. Since the four-sets meet, (2) prevents any
other center from being a leaf. Only the one remaining mark
is then possible, contradicting (1).

Apply [the bounds on ordinary names](three-compensated.md#bounds-on-ordinary-names).
They allow these three losses on arbitrary pairs. The signed
cell construction there now applies. At size six the
[one-symbol argument](three-marks.md#one-extra-symbol)
requires only that **both signs cannot occur** for a common
list of size $p+1$ at two triples, which is exactly what the
ordering above gives. All larger cells in the construction
use the same ordinary bounds. The alternating count gives
the contradiction.
