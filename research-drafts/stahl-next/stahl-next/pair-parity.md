# Descending the square test to two pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Use the [setting of the square test](two-name-parity.md#what-the-test-decides)
with no zero convention at size six. We give a simultaneous choice
at size five. It allows sums of vertices on a nonalternating face.
Thus the conclusion here concerns the two alternatives
[without the requirement of five alternating points](five-palettes.md#coupling-to-the-ordinary-coloring).

For each $C=\{a,b\}$ use the same specified faces $(X,B)$ as in
the square test, with full sides of sizes four and three. Work
modulo two, and suppose the [case of three disjoint triples](five-bridges.md#theorem)
has already been removed. Thus the
[four-sets have a two-coloring](fourset-graph.md#theorem).
For every subcollection $\mathcal E$ satisfying even incidence at
**all** full faces of size six there is a symmetric coefficient
$q(G,F)$ on disjoint **deficient pairs**. The specified boundaries
can all be filled if and only if every such collection gives
$$
           \sum_{\{G,F\}} q(G,F)\,[G,F\text{ interlace}]=0.     \tag{1}
$$
The sum counts unordered pairs. Interlacing means four alternating
points in the fixed ordinary order.

The coefficient is independent of this order. When
every active pair has a name, for fixed $F$ the pairs $G$ with
$q(G,F)=1$ form a graph of even degrees. We give a restriction
on the possible failures of this last property in general.

## Preferences and the size-five chains

For each name $a$ use [the graph on tuples](tuple-graph.md#theorem)
for the family $Y(D)\subseteq\{a\}$. Take opposite decisions
$d_a$ on its edges, retaining the
[special decisions](five-bridges.md#a-decision-on-each-triple).
These are consistent since a compatible neighbor of a special
tuple is its unique special partner. If the family has a triple
with empty list, take decision one on tuples using $a$ everywhere
and zero on those omitting it throughout, subject to the special
rule. This is possible by the
[last assertion of the graph theorem](tuple-graph.md#two-fixed-kinds-of-preference).
If there are disjoint triples, retain the original one-name
decisions. There are then only two tuples, all edges are between
them, and these choices already prefer the tuple using $a$
everywhere if one does so.

For disjoint pairs $G,F$ let $u(G,F)$ indicate interlacing
starting in $G$. For $D$ a triple disjoint from $F$ we have
$$
                   A_5(D,F)=\sum_{G\subset D}u(G,F),             \tag{2}
$$
with $G$ ranging over pairs. Indeed in the
[end-deletion identity](rainbow-pairs.md#signed-faces-and-alternating-words)
a successful deletion has to be from $D$.

At a triple $D$ and pair $F$ with both lists the same singleton
$\{a\}$, place coefficient $y(D,F)$ at the signed $a$ on the
triple and $A_5(D,F)+y(D,F)$ on the pair. Normally set
$y(D,F)=A_5(D,F)d_a(M(D))$. There is one adjustment.
If $d_a(M(D))=1$ and the tuple **never uses** $a$, put
$$
             y(D,F)=\sum_{G\subset D,\ Y(G)\ne\varnothing}u(G,F).
                                                                    \tag{3}
$$
With just one nonempty list take an available vertex on that
side with coefficient $A_5$. With both lists nonempty and more
than one name in the union retain the
[previous choices](five-bridges.md#a-decision-on-each-triple).
Take zero at the other splits of size five, those with side
sizes different from three and two.

### Checking the one-name boundaries

At a four-set opposite $F$ with both lists $\{a\}$, all four
tuples are the same by the [complementary palette](tuple-graph.md#theorem)
at $F$. The formula for $y$ thus applies to all four triples,
also when one has empty list since in that case the tuple
has decision zero. Each pair in the four-set appears twice
in the sum, giving zero by (2) or (3).

At disjoint triples with both lists $\{a\}$, the decisions are
opposite. The adjustment changes nothing. Indeed if a pair of
one triple has empty list, the other triple uses $a$ everywhere
by the complementary palette, and has decision one. Thus the
first has decision zero. An empty pair as short side likewise
makes the opposite triple use $a$ everywhere. The two successful
deletions, if any, give the same signed vertex, as in the
[original check](five-palettes.md#chains-in-increasing-order-of-size).
The cases with unequal lists have a cone target.

At a list $C$ to which the three-disjoint-triple argument applies,
every active triple is special. The adjustment never occurs there,
and the original choices still fill those boundaries.

## The directed coefficient

Fix the remaining $C$ and use the
[notation $n,m$ of the square test](two-name-parity.md#what-the-test-decides),
including zero for nondisjoint arguments. Write $c(X)$ for the
bits of the four-sets, different at intersection at most one.
For a full triple $D$ occurring as a second side and contained
in some active four-set, put $h(D)=c(X)$ for any active four-set
containing it. This is [well defined](two-name-parity.md#localizing-the-first-sum).
Use arbitrary bits on the other full triples.

For two active pairs set
$$
 \begin{split}
  A(G,F)&=\sum_{\substack{D\supset G,\ B\supset F\\
                          D,B\ {\rm full}}}n(D,B)h(D),\\
  p(G,F)&=A(G,F)+A(F,G).
 \end{split}                                                     \tag{4}
$$
Whenever the full-full coefficient $n(D,B)$ is one, the reverse
coefficient is one and $h(D)+h(B)=1$. Thus $p$ counts the same
terms as $A$ without the factor $h(D)$.

Both $A$ and $p$ are graphs of even degrees in either argument
separately, since a triple contributes the edges of a triangle.
For each full $B$, the triples $D$ with $n(D,B)=1$ are a
boundary of four-sets. In particular every pair $G$ occurs
evenly. Thus
$$
         p(G,F)=\sum_{D\supset G,\ D\ {\rm deficient}}m(D,F).    \tag{5}
$$
This vanishes for full $G$ and by symmetry also for full $F$.
Also $A(G,F)=0$ for full $F$, since summing first over
$B\supset F$ gives
$
        m(D,F)=\sum_{X\supset D}\sum_{B\supset F}
                                    [(X,B)\in\mathcal E]=0 .
$
Indeed the inner sum is even by incidence at $(X,F)$ for
every contributing $X$. Here we use the incidence condition
also at faces with no five alternating points. Now (4) gives
the same for full $G$.

## The contribution of the deficient triples

As in the [square test](two-name-parity.md#proof), at a full
triple take the vertex toward the triple on alternating faces
and zero on the rest. This normalization only joins old and new
choices by paths in connected targets and does not change any
square obstruction. Use (2) at full triples in the
[localized formula](two-name-parity.md#a-pair-and-a-triple-must-both-be-deficient).
Their contribution is
$\sum_{G,F}u(G,F)A(G,F)$. At deficient $D,F$ use the coefficient
of $+a$ plus that of $-b$ at size five, orienting $D$ positively.
Indeed on a facet with deficient positive triple and full opposite
triple, the coefficient of the edge $(+a,-b)$ is the coefficient
of $+a$ in its boundary, since that is its only incident edge
when available. For a full positive four-set and deficient opposite
pair the same applies at $-b$. Contributions from full-full
facets are unchanged. The size-five contribution just described
is multiplied by $m(D,F)$, which also explains why a full $F$
can be left out. This gives the same computation as in
[the proof of the test](two-name-parity.md#proof), including
the possibility of two vertices in (3).

Write $R(G,F)$ for the resulting coefficient of $u(G,F)$ from
deficient triples only. We compute $q=A+R$. If $Y(F)=\{a\}$
and $Y(G)=\{b\}$, $R=0$. With the two names exchanged $R=p$.
In fact for $D\supset G$ deficient its name is already determined,
and the two relevant vertices together contribute either zero
or $A_5$. For $Y(G)=Y(F)=\{a\}$ we get
$$
                    R(G,F)=p(G,F)d_a(P(F)),                   \tag{6}
$$
where $P(F)$ is the complementary tuple on $L\cup\{a\}$.
Use any bit if the tuple is not represented. Indeed each deficient
$D$ extending $G$ and avoiding $F$ has precisely this tuple, and
(3) keeps the term at $G$. With both lists $\{b\}$ the corresponding
factor is $1+d_b(P(F))$, using the complement on $L\cup\{b\}$.

If $p(G,F)=1$ in (6), (5) gives deficient triples $D\supset G$
avoiding $F$ and $E\supset F$ avoiding $G$, and (4) gives
disjoint full extensions of the two pairs. Thus $M(D),M(E)$ are
adjacent in the graph on tuples. Indeed if they meet in one
point, neither full extension uses that point since the two
given triples are deficient. So the decisions in the two orders
are opposite. This proves $R(G,F)+R(F,G)=p(G,F)$ for nonempty
deficient pair lists.

## Empty pair lists

Suppose $Y(G)$ is empty and $Y(F)=\{a\}$. We claim
$R(G,F)=0$. By (3) a nonzero contribution requires a triple
$D=G+x$ with $m(D,F)=1$, using $a$ at some entry $I$ and
missing $b$. In $L\cup\{a,b\}$ write $K_I(F)$ for the
complement of the actual palette on $F+(T\setminus I)$.
Then $K_I(F)=M_I(D)\cup\{b\}$.

Every deficient $D'=G+y$ with $m(D',F)=1$ must miss $b$ too.
Otherwise it misses $a$ and uses $b$ at $I$. Take $B=F+v$
with $n(D,B)=1$ and $X\supset D$ with $(X,B)\in\mathcal E$.
If $v\ne y$, $B$ avoids both $D,D'$. At each marked pair
$J$ disjoint from $I$ its entry avoids $a,b$, impossible since
$G$ has empty list and $B$ avoids $G$. Hence $v=y$. Similarly
some opposite triple $F+x$ occurs for $D'$. The other triple
on $X$ containing $G$, formed by adjoining the fourth point
of $X$, avoids both $F+x$ and $F+y$. At each $J$
disjoint from $I$ the entries on these last two triples use
$a$ and $b$ respectively, by the empty pair $G$ and the
opposite entries on $D',D$. So the entry at $I$ on the new
triple can use neither, impossible inside $K_I(F)$.

Consequently all contributing triples have the same tuple and
the same decision. If $R(G,F)=1$ then $p(G,F)=1$. There is a
deficient extension of $F$ avoiding $G$ by (5). It uses $a$
in every entry since $G$ is empty of names. By the same argument
as in (6) its tuple is compatible with $M(D)$, contradicting
the occurrence of $a$ in $M_I(D)$. This proves the claim.
In the reverse order $R(F,G)=p(G,F)$ since all deficient
extensions of $F$ avoiding $G$ have to use $a$. Exchanging
$a,b$ replaces $R$ by $R+p$ by (2) and (5).

If both pair lists are empty, each deficient extension counted
in (5) uses its one name in every entry. The same fourth-point
argument shows that these names must all agree for a fixed
order of $G,F$ when there are any such extensions with coefficient
one. For $p=0$ we get zero in both orders. For $p=1$ the two
names must differ, since otherwise the two tuples would again
have to be compatible on the same one-name list. This finishes
the symmetry check. Grouping the two orders in
$\sum_{G,F}u(G,F)q(G,F)$ proves (1), since the same square
toggles as in the original test give all the freedom at size six.

## When a degree can be odd

For fixed $F$, before (3) the contribution at each deficient
triple $D$ is constant over its three pairs in the expansion
by (2). Each such triangle has even degrees. Thus if $q(-,F)$
has an odd degree at $i$, some adjusted triangle must have lost
exactly one of its two edges through $i$. In particular, writing
$Y(F)=\{a\}$ after exchanging the names if necessary, there
must be $D$ with all the following properties.

* $m(D,F)=1$, $Y(D)=\{a\}$ and $i\in D$.
* $M(D)=P(F)$ omits $a$ throughout but has decision one.
  Thus the sites at $F$ with three marks all use $a$.
* Of the two pairs in $D$ containing $i$, one has empty list
  and the other has list $\{a\}$.

In particular no such degree occurs if no active pair is empty
of names, or if there is an ordinary triple with empty list
anywhere, by the rule for the decisions.
