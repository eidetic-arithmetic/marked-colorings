# Filling all squares at five marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take five designated points $T$ with arbitrary nonnegative
integer weights of total $W$, and $m\ge9$ ordinary points $U$.
Suppose $m-4+W$ names supply demand $1+e(S)$ on the five-sets,
where $e(S)$ is the weight in $S$, with disjoint palettes on
disjoint sites. Trim each site to the demand in any way.

Let $L$ be the $W+1$ names on $T$ and $O$ the remaining
$m-5$ names. Define $Y(A)$ to consist of the names outside
$L$ used inside $T\cup A$ at sites with **at least two ordinary
points**. Let $f$ denote the chosen ordinary coloring.

There are disjoint ordinary four-sets $X,B$ with
$$
 \begin{gathered}
                   Y(X)=Y(B)=C,\qquad |C|=3,\\
       f(X+u)=f(B+u)\quad (u\in U\setminus(X\cup B)).
 \end{gathered}
$$
These $m-8$ ordinary names are distinct. They are precisely
the names of ordinary sites avoiding $X$, and also precisely
those of ordinary sites avoiding $B$.

In fact in the [construction by growing lists](five-palettes.md#chains-in-increasing-order-of-size)
one can fill **every** boundary through size seven with just
these lists, before using any coupling to the ordinary coloring.
Thus the remaining problem at five marks concerns the sphere
on three names at size eight. This result does not require
the traces to contain five alternating points.

## Which sites are needed

Excluding sites with just one ordinary point retains the
list inclusions and the complementary palette relations on
ordinary pairs and triples. In all the local palette results
used below, only the actual sites on ordinary pairs, triples
and four-sets are needed, in addition to $T$. In particular
the [three-block count](five-blocks.md#a-color-on-three-copies-of-the-pairs)
uses the ten entries at a triple, the five sites with one
**mark** at a four-set, and the complementary palettes at a
pair. A one-name family here consists of triples $D$ with
$Y(D)\subseteq\{a\}$. On each of their pairs the required
complementary relation still holds.

In the chain construction use zero on sides of sizes other
than three and two at size five. The two lists at a triple
and a disjoint pair cannot both be empty since complementary
sites with two and three marks need $W+2$ names. On larger
faces not containing such a split, all incoming chains are
zero and we continue with zero. On those containing a split
the lists are nonempty in union. When a side has at least
five points the lists differ by the name of an ordinary
site on that side. Thus the check through size seven only
requires the one-name case at size six and the two-name
case at size seven.

## Making the choices once

Use the [size-five chains and one-name check](pair-parity.md#preferences-and-the-size-five-chains),
with the following refinement. For each $a$ write $P(F)$ for the
[complementary tuple on $L\cup\{a\}$](pair-preferences.md#the-lists-and-the-graph),
when $Y(F)=\{a\}$. This notation here is for a tuple on the
marks. We will use words for the ordinary names off a trace.

When the one-name family $\mathcal H_a$ is intersecting and
there is no ordinary triple with empty list, take the bit
$d_a$ **at the pair $F$** from the
[pair preference theorem](pair-preferences.md#theorem).
On a disjoint triple $D$ and pair $F$ with the same singleton
list, use this bit in the size-five formula in place of the
bit at $M(D)=P(F)$. In all other cases keep the previous
choices. In particular for a one-name family containing
disjoint triples keep the decisions on its two tuples.

At a four-set opposite $F$ in the one-name check, the same
bit is still used on all four triples. The check at disjoint
one-name triples is unchanged. Also all special decisions are
preserved, so the [common edge for three disjoint triples](five-bridges.md#the-choice-for-three-disjoint-triples)
still fills all the boundaries it handled. These choices can
be made before considering individual two-name lists.

## Checking symmetry

Fix one remaining list $\{a,b\}$ and any collection
$\mathcal E$ from the [interlacing test](pair-parity.md#result).
We use the incidence condition at all size-six faces with
both lists full. Write $p=A+A^{\rm T}$ and $q=A+R$ as
[in the calculation at pairs](pair-parity.md#the-directed-coefficient).

We verify explicitly why the altered choices still give a
symmetric $q$. In the new cases the bit at a triple opposite
$F$ is constant for fixed $F$. Thus the calculation of $R$
at [empty pair lists](pair-parity.md#empty-pair-lists) is
unchanged. There the only compatibility needed for two
triples both using the same name follows from the edge of
the graph on tuples, independently of the chosen bits.

At pairs with distinct nonempty lists the two orders still
give $R=0,p$ in some order. If $Y(G)=Y(F)=\{a\}$ then
$$
                     R(G,F)=p(G,F)d_a(F)                      \tag{1}
$$
in the changed cases, and likewise for $b$ with the
complementary bit. Suppose $p(G,F)=1$. Then

* there are deficient triples $D\supset G$ and $E\supset F$,
  each avoiding the other pair, with $m(D,F)=m(E,G)=1$,
  by [formula (5)](pair-parity.md#the-directed-coefficient),
* there are disjoint full triples $C\supset G,B\supset F$,
  each with a disjoint full four-set, by formula (4) there
  and symmetry of $n$ on full triples.

Here deficient and full refer to the list $\{a,b\}$. The
deficient triples both have list $\{a\}$. In the changed
cases they intersect, so they have the form $G+x,F+x$.
This is exactly an edge of the pair preference graph.
The two bits in (1) are opposite, as required. Thus the
[interlacing formula](pair-parity.md#result) applies.

## Checking even degrees

By the [odd degree criterion](pair-parity.md#when-a-degree-can-be-odd),
a failure at fixed $F$ requires, after renaming if necessary,
$Y(F)=\{a\}$, a tuple $P(F)$ omitting $a$ throughout but
having decision one, and an empty pair disjoint from $F$.
It is precisely the deletion of summands at empty pairs in
the size-five formula that could produce the odd degree.
This cannot occur with an empty triple anywhere by the
original choice, and the new prescription rules it out
when $\mathcal H_a$ is intersecting.

Suppose $\mathcal H_a$ has disjoint triples. If its preferred
tuple omits $a$ throughout, so does the other tuple. Indeed
these choices prefer the tuple with more occurrences of $a$
unless special. The special decision on a tuple omitting $a$
is zero. We show that
$$
             p(G,F)=0 \qquad\text{whenever }Y(G)=\{a\}.       \tag{2}
$$
This suffices since $R(G,F)$ vanishes at $Y(G)=\{b\}$ or
$\varnothing$ by the formulas in the interlacing test, and
$A(-,F)$ has even degrees.

Suppose (2) fails. Take $D,E,C,B$ as in the symmetry check.
Here $D,E$ may be disjoint. Both $P(F),P(G)$ omit $a$.
Take an empty pair $H$ disjoint from $F$. The triples $D,E$
must meet $H$, since otherwise they use $a$ in every entry.
The full triples $C,B$ omit $a$ in all their entries by the
complementary palettes at $F,G$. They too must meet $H$,
since avoiding $H$ would force $b$ in every entry, impossible
by the [opposite four-set](pair-preferences.md#two-steps-from-a-prescription).

Write $B=F+v,E=F+y$. Then $H=\{v,y\}$ since $B\ne E$.
Both avoid $G$, so $G$ misses $H$. As $C$ avoids $B$ this
forces $C=G+y$, whence $D=G+v$. But $m(D,F)=1$ requires
a full triple containing $F$ and avoiding $D$ with a disjoint
full four-set. It too must meet $H$ by the same argument at
$G$. Its only possibility is $F+y=E$, which is deficient.
This contradiction proves (2). Hence $q$ has even degrees
in all cases.

## Only the sphere on three names remains

If $q(G,F)=1$, one of $A(G,F),A(F,G)$ must be one. Indeed
if both vanish then $p=0$ and every formula for the correction
gives zero, including (1). Thus we have disjoint full triples
$C\supset G,B\supset F$ with $n(C,B)=n(B,C)=1$.
Choose $(X,B),(Z,C)$ in $\mathcal E$ with $X\supset C,Z\supset B$.
Each four-set avoids the opposite pair and they can meet
only in their fourth points. The [four-set witness theorem](crossing-pairs.md#theorem)
now gives zero in the interlacing test for every $\mathcal E$.
Thus all square boundaries can be filled. The changes at
size six are independent across the two-name lists since a
full square determines its list uniquely. Every other required
boundary through size seven fills by the usual cone or sphere
argument.

Apply [the coupling at size eight](five-palettes.md#a-boundary-from-each-direction).
No extra name was added at size seven. The nonzero link has
two sides of size four, and its lower factor must use three
names in both signs, all from the respective lists $Y$.
These two lists must be equal and of size three. Indeed the
lower factor after removing the four auxiliary symbols is a
two-cycle in the allowed complex. If it bounds there, joining
a filling with the upper cycle gives a filling in the target,
since each list avoids all ordinary names on sites missing
its trace. This would contradict the nonzero top cycle. Thus
the complex is a two-sphere, since unequal lists give a cone
and equal lists of size $h$ a sphere of dimension $h-1$.
[Reading the upper factor](five-palettes.md#reading-the-two-factors)
gives exactly the ordinary coloring assertions of the theorem.
