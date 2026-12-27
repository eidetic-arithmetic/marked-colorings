# Filling a circle by fixing the edge between signs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In the [five-mark alternative](five-palettes.md#coupling-to-the-ordinary-coloring),
in the case of a triple opposite a four-set let $C$ be the two
common names outside the palette $L$ at the marks. Call a trace
$A$ active when $Y(A)\subseteq C$, with $Y$ as in that result.

One can require in addition that for **every** active triple $B$
disjoint from an active four-set, the active triples avoiding $B$
are pairwise intersecting.

This applies to the alternative for each order of the ordinary
points, with its five alternating points and its conclusions for
the ordinary palettes. The same refinement applies to the
[version without ordinary palettes](five-palettes.md#theorem).
It is enough to show how to fill all the size-seven boundaries
with two common names whenever the additional requirement fails.
We give one simultaneous choice of the smaller chains, valid for
all the two-name lists.

## A decision on each triple

Use the [chains in increasing order of size](five-palettes.md#chains-in-increasing-order-of-size).
An alternating five-point face has a triple $D$ and an opposite
pair $F$. The sign of its vertex will be that of $D$ if
$d(D)=1$, that of $F$ if $d(D)=0$. We require that the indicated
side have some name outside $L$. Within that side use any such
name in its list $Y$.

Fix an order on $L$. Use a special rule for a triple whose
ten palettes on adjoining pairs of marks have the form
$$
          M_{ij}(D)=R_i\cup R_j\cup\{r\},
          \qquad |R_i|=w_i ,
$$
with all five $R_i$ and the singleton mutually disjoint. This
description is unique. The common intersection gives $r$,
and the intersection in the pairs through $i$ gives $R_i$
after omitting $r$. Write $Z$ for the union of the entries,
of size $W+1$.

* If $Z=L$, put $d(D)=0$.
* If $Z\setminus L$ is one name in some $R_i$, let $s$ be
  the unique name in $L\setminus Z$. Put $d(D)=1$ just when
  $r$ is higher than $s$.
* Otherwise put $d(D)=1$.

These choices are possible. In either case of decision zero
some entry of the tuple is contained in $L$. The complementary
site on $F$ needs a name outside $L$ since together they
need $W+2$. For decision one the tuple uses an outside name.

On all other triples put $d(D)=0$ if $Y(D)$ is empty, use the
[one-name decision](five-palettes.md#only-two-tuples-in-the-presence-of-disjoint-triples)
if $Y(D)$ is a singleton, and put $d(D)=1$ otherwise.
In the singleton case, a pair $F$ with empty list is itself
active for that one name, so again the decision is possible.

These choices preserve the size-six check for one name $u$.
On traces with $Y\subseteq\{u\}$ they agree for equal tuples.
For the nonspecial rule, if there are disjoint triples use the
same preference on their two tuples even on an empty list, as
[proved there](five-palettes.md#only-two-tuples-in-the-presence-of-disjoint-triples).
In the absence of disjoint triples the nonspecial rule just tests
whether $u$ occurs in the tuple. Moreover disjoint triples still
receive opposite decisions. Indeed if one has the special form,
the other must have the same form with $r$ replaced by the one
unused name in $L\cup\{u\}$. At $ij$ the three opposite entries
on pairs avoiding $i,j$ exclude $r$ and every $R_k$ except
$R_i,R_j$. This gives the assertion by size. The two decisions
are opposite whether $u$ lies in a star $R_i$ or is one of
the two distinguished names.

## The only edges that matter

A size-six face has zero or two alternating five-point facets.
For an alternating word one can delete either end. Otherwise
a successful deletion requires exactly one repeated adjacent
sign and one deletes either member of that repetition.

Use zero in the first case of no facets. For two vertices of
the same sign use the edge between them, or zero if equal.
Call opposite signs a switch. In this case choose one edge
from a positive to a negative vertex **with different names**,
and join its ends to the given vertices by same-sign edges,
again omitting repetitions. This is always possible. Both sides
have names, and if just one name occurred the decisions would
give the same sign. Use reversed choices on reversed faces.

At a size-seven face with the two lists equal to $C$ of size two,
the sum of these paths on its facets is a cycle on a square. Each
switch in this boundary has union of its lists exactly $C$.
If all switches use the same edge between signs, the cycle is
zero, since the other edge between signs is absent. Thus it
suffices to coordinate the choices at switches separately for
each $C$.

## The choice for three disjoint triples

Suppose the new requirement fails for $C$. Apply
[three disjoint triples](five-blocks.md#theorem) with $N=L\cup C$.
Fix one such partition for the entire list $C$. Every active
triple has the special form above, with the same five star sets
and with $r$ one of the three labels. Disjoint triples have
distinct labels.

At sizes three and three, a switch must use both triples and
their decisions must agree. At sizes four and two, a switch
must use two triples on the four-set with different decisions.
These are the only sizes at which a switch can occur.

### Both outside names lie in stars

All decisions are one. Each active triple has both names available.
Only two triples can give a switch. In the graph of ordered pairs
of disjoint active triples under the [moves](five-blocks.md#theorem),
the components occur in distinct reversed pairs. Assign one name
of $C$ to the first side and the other to the second throughout
a component, with reversed assignments on its partner. Use that
edge at switches. In a size-seven face of sizes four and three,
any two triples on the four-set are related by a move with the
opposite triple fixed. Thus all switches use the same edge.

### At most one outside name lies in a star

Exactly two of the labels have decision one. Associate them
bijectively with the names of $C$ as follows. When neither name
is in a star, the two outside labels themselves have decision one.
When one outside name is in a star, the outside label and the
higher of the two labels in $L$ have decision one. Associate
the outside label to itself and the higher inside label to the
outside star name. In both cases the associated name is available
at every triple of that label.

At two triples giving a switch, both have decision one since the
zero label is unique. Use their associated names. At a four-set
opposite a pair giving a switch, use on the four-set the name
associated to the decision-one triple, and on the pair the other
name. Indeed the pair avoids triples of two distinct labels. For
each $ij$ its list $K_{ij}$ from
[the pair test](five-blocks.md#pairs-that-exclude-one-label)
is exactly $R_i\cup R_j$ and those two labels. The actual
complementary palettes on the pair therefore use the third label
and, between them, all five star sets.

To see agreement at a four-set opposite a triple $B$, every
triple on the four-set has label different from that of $B$.
If $B$ has decision zero there are no switches. Otherwise every
switch, of either kind, uses the name associated to the label
of $B$ on its side. This proves agreement.

For all other lists one may choose the edges arbitrarily.
The size-seven fill just proved removes the stated cases in
the [original construction](five-palettes.md#chains-in-increasing-order-of-size).
For the [coupling](five-palettes.md#coupling-to-the-ordinary-coloring),
use the extra ordinary name there only on the remaining
two-name boundaries. The rest of either argument is unchanged.
