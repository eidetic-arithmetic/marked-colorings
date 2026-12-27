# Transferring some units and omitting the other lists

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Three groups of damaged sites

In the [three-mark problem](three-marks.md#theorem) take
$m\ge13$ ordinary points and three marks $T$ of arbitrary
nonnegative integer weights of sum $W$. Allow the following
groups of changes to the demands $1+e(S)$.

1. On one specified ordinary four-set omit all single-mark
   columns. Alternatively, at one ordinary triple omit all
   columns with two marks.
2. Omit every extension of a fixed four-set having one mark.
3. On extensions of a fixed four-set having two marks, omit
   the two-mark sites and allow a loss of one on the top site
   (the extension containing all three marks).

Allow two groups in total, or three if $m\ge17$. At most
two may be of the second or third type, and at most one of
the third. Then the price is still **$m-5+W$**.

Use one [symbol per group](across-blocks.md#two-variations-on-the-three-mark-price),
with the signs allowed by its ordinary traces. The first type
never permits both signs on a nonempty face. The others have
traces consisting of a fixed set with at most one more point.
Thus both signs require each side to have size at most one.

Suppose a saving with $p+2+W$ names, $p=m-8$. Ordinary choices
are intact and at most one top pair has a loss. In the
[ordinary lists](sink-blocks.md#a-price-with-losses-inside-disjoint-groups)
this gives at most $p+2$ names off pairs and $p+1$ off triples.
The [growth table](sparse-growth.md#omitting-everything-inside-six-points)
gives at most $p+3$ off singletons and $p+4$ in total. Only
the two endpoints of the possibly damaged pair can have
more than $p+2$ at a singleton. If $m\ge17$, the
[stronger bounds](sparse-growth.md#theorem) at excess at
most one and then zero give $p+2$ and $p+3$ respectively.

In the [column comparisons](sink-blocks.md#comparing-the-columns)
use index 1 chosen to avoid the one column of $K$ damaged
by a group of type 3, if present. Each other group affects
at most one triple. Thus a four-set always contains a triple
intact in column 1. In the absence of group signs all
comparisons with a side at the exact trace are intact as
before. The [fillings](sink-blocks.md#filling-the-cells)
apply through total size three since no triple has a list
larger than $p+1$.

At total sizes one and two, even with $*$ and two group
symbols the common size is at most $p+5$ whenever the
common ordinary size is at most $p+2$. If the latter is
$p+3$, a singleton must be at an endpoint of the damaged
pair. The type 3 symbol then cannot have both signs since
every trace contains both endpoints. Thus at most one group
symbol is common and $p+5$ still suffices. The whole target
has at most $m-1$ symbols, giving the contradiction.

## Allowing further classes in the transfer

Use the hypotheses of
[paying earlier losses](across-blocks.md#paying-the-losses-of-earlier-erasures),
but split the units $I$ there into two sets $A,D$. Require
the hypotheses on the four-sets only at $A$, and require
that $A$ meet every block. At each $i\in D$ instead take a
class with four-set $Q_i$ containing one or two points of
the retained $T$. Suppose their extensions, one list per
$i\in D$, and the single-mark column lists at the distinct
$Q_i$ for $i\in A$, satisfy the preceding group limits.

This too is impossible. After erasing the Hilton–Milner
classes erase the classes at $D$ directly with their units.
Their only possible additional losses are on the indicated
extensions. These all contain a point of $T$, so leave intact
the selecting sites for [joint repair](joint-repair.md#choosing-the-names)
at $A$. The payments for earlier losses work unchanged,
including at a site where we also allow a new loss. All
ordinary sites are supplied, and we may use the theorem.

### Three traces containing the same retained mark

There is one useful additional case at $n\ge20$. Take
three units $I$ and suppose every block contains all three.
Each $Q_i$ consists of a **common retained mark $v$ outside
all blocks** and three originally ordinary points. Again
there is no saving. With at most two distinct traces just
erase all the classes, as in the last case of
[the shared point proof](across-blocks.md#five-or-six-centers-among-eleven-units).
The three units pay the earlier losses, and all remaining
shortfalls lie on the two groups of extensions.

If all three traces are distinct, at one $i\in I$ first
[keep just the survivors](repair.md#keeping-the-surviving-exceptions)
by processing other names at $Q_i+i$. Neither other chosen
class serves this site, since its three originally ordinary
points differ. No chosen Hilton–Milner class serves it
either. Thus the operation leaves those classes unchanged.
Each survivor is $Q_i+t$ at a marked leaf. If $t$ is a unit,
its full palette equals that at $Q_i+i$. In particular it
cannot be another $j\in I$, since the class at $j$ would
serve $Q_i+j$ through the common point $v$.

When all indicated classes and units are erased, a surviving
exception with leaf a Hilton–Milner center is paid by that
unit. Its class misses the site since $Q_i$ misses every
block. No other selected class can have an exception at that
same site. Earlier losses on blocks are paid at least by the
two unchanged centers of $I$, whose classes are absent from
the common palettes. The remaining losses from $i$ are limited
to $Q_i+t$ with $t\in T-v$. These are on one ordinary triple.
This gives a first-type group alongside two of the second
type, and finishes the proof.
