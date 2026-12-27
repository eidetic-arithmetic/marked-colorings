# All four names in each projection

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use [the eleven-point profile](Five-Lift.md#theorem) and its
notation. A deficient four-set $X$ at sixteen without a five-extension
choice has three row classes on $Y$, whose four-element cores have
union $P$ of size eleven. They overlap only at one point $d$, used
twice. There are four empty-core names, called ordinary below.
Write $v$ for the point of $Y$ off $P$.

Remove any $y\in P$ and pair $U=P-y$ so each row contains an
internal pair of this matching. **Trim the ordinary palettes independently**
on the 32 choices of one endpoint per pair. Keep one ordinary name
per choice plus one extra if the choice contains $d$. The choices
use

* **all four ordinary names** when $y\ne d$,
* **at least three ordinary names** when $y=d$.

Such matchings always exist. Even after $y$ is removed each row
has at least two points other than $d$ available privately. In
particular **each ordinary name has empty common intersection
on $P$ apart from a possible common point $d$**. The original
empty-core condition concerns the larger set $Y$. This conclusion
rules out moving all the exceptions at an undoubled point to $v$.

## Paying for both omitted points

Write $w_t=a_t-1$ on $P$, which is one at $d$ and zero elsewhere.
Thus $s_t=e_t-w_t$ on $P$ and $s_v=1+e_v$. Each full choice $A$
of the matching needs at least $1+w(A)$ ordinary names because
no row fits, and the singleton families contribute at most
$e(A)-w(A)$. Together with its opposite this requires at least
$z'=2+w(U)$ ordinary names.

Suppose there are just $z'$ ordinary names on the full choices
after trimming. Opposite trimmed palettes partition these $z'$
names. Thus every ordinary name used but discarded at a choice
belongs to the $4-z'=1+w_y$ spare names omitted in the trimming.

Use [tight traces](Five-Lift.md#how-an-edge-forces-the-outside-singleton-families)
on $U$, defined using the trimmed palettes. As there, the
four-set $R$ opposite a tight four-set $T$ is tight. The two
choices through $T$ together use at least $z'-w(R)$ names.
This leaves at most $w(R)$ of the $z'$ names available on
$R+y$ and $R+v$. No row fits either site, by the internal
pair condition. At $R+y$ the singleton supply is at most
$e(R)-w(R)+e_y-w_y$, so **every spare name is necessary**,
and all singleton families there are compulsory. The same
applies at $T+y$. Since $T+y$ and $R+v$ are disjoint, no
spare name can occur at $R+v$. Thus its singleton supply
$e(R)-w(R)+1+e_v$ is compulsory too.

In particular **every full choice incident to a tight edge uses
every singleton family at its points**. Indeed it is disjoint from
the opposite four-set extended by $y$, excluding all spare names.
Thus its trimmed ordinary palette is its full ordinary palette.

Now take a tight subtrace $D\subseteq T$. At sites $D\cup I$
with $I\subseteq X$ and $|D|+|I|=5$, comparison with $R+y$
and $R+v$ excludes the spare names and the singleton families
of both omitted points. At most $w(D)$ of
the $z'$ names are possible by tightness.

To bound the singleton families we need a full choice disjoint
from $D$ through each possible center $u\in U\setminus D$, incident
to a tight edge. For $u$ outside $T$, take one of the two choices
through $R$. For $u\in T\setminus D$ there is no singleton family
if $u=d$, since $e_d=w_d=1$. Otherwise flip the coordinate of
$u$ into both choices through $R$. If this coordinate avoids $d$
and neither resulting choice is incident to a tight edge, each
of the two flips preserves the palette. Indeed the endpoints
have the same weight, so different palettes make the edge tight.
But then the edge between the new choices is tight, a contradiction.

The only possible missing witness is therefore at the partner
of $d$ when the trace omits this pair. Apart from precisely the
relaxation allowed in the [ten-point test](Five-Lift.md#the-finite-test),
the singleton families supply at most $e(D)-w(D)$. Thus the
$3+e(X)$ names of the row classes and the classes absent from $Y$
must still supply $1+e(I)$.

At $z'=3$ this contradicts that test. At $z'=2$ the full choices
carry opposite signs, and every
subtrace of a sign-change edge is tight since its two choices
already have no common ordinary name. Apply
[the split-edge theorem](Lower-Split.md#theorem). This proves
the claimed bounds.

## Equal repeated names across a change of one point

Here is a second constraint on the same profile. Declare a trace
$A\subset P$ of size two to four active if, for every $I\subseteq X$
with $|A|+|I|=5$, the site $A\cup I$ receives at least $1+e(I)$
of the $3+e(X)$ names specified above. At an active four-set
choose this many names in each of its four columns $A+i$,
$i\in X$. Some name repeats across two columns by counting.

Take two active four-sets $A,B$. If two disjoint active triples
avoid $A\cup B$, then **there is just one name used in two
or more distinct columns across these four-sets together**.
Indeed if two names each occur in two distinct columns, partition
$X$ into two pairs splitting both of those pairs of columns.
This is possible since each unwanted pairing excludes just one
of the three partitions. Extend the disjoint triples by these
two complementary pairs. Both names are forbidden on each
of the resulting sites by the uses in the opposite columns.
Yet together the sites need $2+e(X)$ distinct names of the
specified $3+e(X)$, a contradiction.

In particular one cannot reach a disjoint four-set by exchanges
at which such two triples always exist. The repeating name
would remain constant, whereas it cannot occur at any column
of a disjoint four-set.

There is a further constraint at every active pair $F$. The
disjointness graph of active four-sets avoiding $F$ is bipartite.
In each column $i$ the allowed names lie in a single list of
size at most $2+e_i$ by comparison with the site
$F\cup(X-i)$. On an odd cycle at most one name per list can
be missing at a majority of vertices. Thus at least $1+e_i$
names appear at a strict majority in each column. Two distinct
columns have disjoint majorities by shifting one around the
cycle by one edge. This would require $4+e(X)$ names.
