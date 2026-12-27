# An exact parity test for the face with two names

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## What the test decides

Use the [construction on growing lists](five-palettes.md#chains-in-increasing-order-of-size)
and its [choices at size five](five-bridges.md#a-decision-on-each-triple).
Here is a necessary and sufficient condition to fill any specified
collection of the two-name boundaries **simultaneously**, keeping
the images through size five. One need not choose a single common
edge between signs on each boundary. Arbitrary paths and sums of
paths are allowed.

Fix a two-name list $C=\{a,b\}$. Call $X$ active if
$Y(X)\subseteq C$, full if equality holds, and deficient if
the inclusion is strict. Fix an ordinary order. Write $A_j(D,F)$
for the indicator that the signs alternate on the whole of the
two disjoint sides, of total size $j$. Use coefficients modulo two.

The test applies to **any** collection of disjoint full
four-sets $X$ and triples $B$, in either orientation. Represent
a face by $(X,B)$ with the four-set first, identifying the
reversal. We can require the chain at size six to be zero
whenever there are no five alternating points. This convention
retains the alternating conclusion of the original argument.

Take a subcollection $\mathcal E$ such that

* each face of size six with both sides full and containing five
  alternating points occurs an even number of times as a facet,
  identifying reversals.

Call this the incidence condition. For a full triple $B$, an
active triple $D$ and an active pair $F$ put
$$
 \begin{split}
 n(D,B)&=\sum_{X\supset D} [ (X,B)\in\mathcal E ],\\
 m(D,F)&=\sum_{B\supset F}n(D,B).
 \end{split}                                                   \tag{1}
$$
Only disjoint arguments are used. At an alternating pair of
full triples the incidence condition gives $n(D,B)=n(B,D)$.
When $F$ is full and $A_5(D,F)=1$ it gives $m(D,F)=0$, by
summing first over the four-sets extending $D$.

Write $d(D)$ for the size-five decision, one toward the triple
and zero toward the pair. For two deficient sides put
$$
 t(D,F)=d(D)[a\in Y(D)]+(1-d(D))[b\in Y(F)] .
$$
For alternating sides this is determined by the forced name
if one side is empty of names. For $Y(D)=\{a\}$ and $Y(F)=\{b\}$
both indicators are one and $t=d(D)+(1-d(D))=1$. In the reverse
case both indicators are zero. For coinciding
singleton lists it is the [one-name decision](five-palettes.md#only-two-tuples-in-the-presence-of-disjoint-triples)
or its complement, with the chosen tie rule.

**All the specified boundaries can be filled if and only if
every such $\mathcal E$ gives zero in**
$$
 \begin{split}
 &\sum_{\{D,B\}\ {\rm full}}
                  n(D,B)A_6(D,B)\\
 &\qquad +\sum_{D,F\ {\rm deficient}}
                  m(D,F)A_5(D,F)t(D,F).                         \tag{2}
 \end{split}
$$
The first sum counts unordered disjoint triples, the second
disjoint triples and pairs. In particular only the decisions on
deficient triples enter the second sum. Changing the decisions
on full triples while preserving admissibility cannot change
the answer.

If the convention of zero on nonalternating faces is dropped at
size six, require the incidence condition at **every** face of
size six with both sides full. The same test works.

## Proof

At size six take the [paths between the two vertices](five-bridges.md#the-only-edges-that-matter).
Every size-six face under consideration with both sides full
targets a square. We can toggle its path by the whole square,
simultaneously on its reverse. This is all the freedom in a
one-chain with given boundary. On other size-six faces below the
specified cells the target has no one-cycles. A full square
determines $C$ uniquely, so these changes are independent across
different two-name lists.

In a size-seven boundary oriented with $X$ first, the coefficient
of the edge $(+a,-b)$ determines the cycle on the square. Each
toggle changes that coefficient on every incident boundary even
when it uses the reverse orientation. Thus vanishing of the
sum of the original coefficients on every subcollection satisfying
the incidence condition is necessary and sufficient. Indeed the
orthogonal complement of the column space of the incidence
matrix is the kernel of its transpose.

We compute that sum. For convenience set $d=1$ on full triples.
This simplification is harmless even for an initially different
choice. To change a size-five vertex with a full triple, join the
old and new vertices by a path in the size-five target. This
target is connected since it contains both names on one side.
Add the path to each size-six coface, using opposite paths on
reversed faces. This changes their boundaries as required and
does not change any size-seven sum, since each size-five face
occurs twice. It respects the zero convention since only
alternating size-five faces are changed. The indicated side for
decision one has names available.

At two triples a switch between signs occurs only at an
alternating six-point word. Otherwise two successful deletions
remove the same sign and leave the same long side. At an
alternating word the switch occurs just when the two decisions
agree. If both triples are full they agree, and the two
orientations contribute coefficients summing to one, since just
one edge between signs was used. The incidence condition gives
the first sum of (2).

If $D$ is deficient and $B$ full the switch requires $d(D)=1$,
and its contribution in the orientation with $D$ first is
$d(D)[a\in Y(D)] A_6(D,B)$. Use
$$
                  A_6(D,B)=\sum_{F\subset B,\ |F|=2} A_5(D,F).
$$
For an alternating six-point word exactly one end deletion
removes a point of $B$. Otherwise the successful deletions in
$B$ occur in pairs or not at all. Thus the contribution summed
over $\mathcal E$ uses the coefficients $m(D,F)$ in (2).

At sizes four and two, full $F$ contributes zero by the
incidence condition. For deficient $F$ a switch uses the edge
$(+a,-b)$ exactly when $b\in Y(F)$. The switch indicator is
$$
           \sum_{D\subset X,\ |D|=3} A_5(D,F)(1-d(D))
$$
since it counts negative endpoints modulo two. Only deficient
$D$ contribute. This supplies the other term in $t(D,F)$
and proves (2).

## Localizing the first sum

In the remaining case of the [four-set graph theorem](fourset-graph.md#theorem)
give the active four-sets bits $c(X)$ so adjacent ones differ.
For each full $B$ contained in some active four-set $Y$, set
$h(B)=c(Y)$ if there is a four-set $X$ with $(X,B)\in\mathcal E$.
This is well defined since **every** such $X$ meets **every**
such $Y$ in at most one point. Give an arbitrary bit to the
other full triples.

The first sum of (2) equals
$$
             \sum_{D\ {\rm deficient},\ B\ {\rm full}}
                       n(D,B) A_6(D,B) h(B).                    \tag{3}
$$
Indeed a nonzero term at full $D,B$ requires both directions
of extension. Thus $h(D)+h(B)=1$. On the other hand at every
fixed $B$ the sum over **all** $D$ of $n(D,B) A_6(D,B)$ is zero.
For any $X$ opposite $B$, the alternating six-point deletions
of $X$ from the word on $(X,B)$ occur in pairs. This proves
(3), including the freedom at triples in no four-set.

## A pair and a triple must both be deficient

The bare triples, which are in no four-set, require no special
treatment for the next formula. Give each full $D$ the bit
$h(D)$ above, and extend $t$ by
$$
                     t(D,F)=h(D)\qquad(D\text{ full}).
$$
Then **the entire test (2)** is just
$$
          \sum_{\substack{D\ {\rm active}\\F\ {\rm deficient}}}
                         m(D,F)A_5(D,F)t(D,F).                 \tag{4}
$$
Here $D$ ranges over all active triples and $F$ over deficient
pairs disjoint from them. In fact summing over all pairs for
each full $D$ contributes
$\sum_B n(D,B)A_6(D,B)h(D)$, by the end-deletion formula.
For the alternating terms $n$ is symmetric at full triples and
$h(D)+h(B)=1$ whenever the coefficient is one. Hence this is
exactly the first sum of (2) on summing over $D$. Terms at full
pairs vanish by the incidence condition.

In particular if (2) is odd then

* some member $(X,B)$ of $\mathcal E$ has a deficient triple
  $D\subset X$ with $A_5(D,F)=1$ for a pair $F\subset B$,
* some member $(X,B)$ has a deficient pair $F\subset B$ with
  $r(X,F)=1$ and an alternating $D,F$ for $D\subset X$, where
  $r(X,F)=\sum_{B\supset F}[(X,B)\in\mathcal E]$.

For the first assertion use the second sum of (2) if odd.
Otherwise (3) is odd and the end-deletion identity supplies $F$.
For the second assertion use (4) and sum first over
$X\supset D$ in the definition of $m$. The two members need
not be the same.

There is another useful way to read (4). For any fixed $X,F$
the alternating $D,F$ on triples $D\subset X$ come in pairs,
or there are none. Thus some pair of such triples has **different**
bits $t$ at the same $F$, with $r(X,F)=1$. For an $F$ with list
$\{a\}$, the bit on deficient triples is one exactly on the
decision-one triples with list $\{a\}$. For list $\{b\}$ it
is zero exactly on decision-one triples with list $\{b\}$.

If every full $B$ appearing in $\mathcal E$ is contained in some active
four-set, (2) can be written using deficient triples **and**
deficient pairs only. Namely, set
$$
                    r(X,F)=\sum_{B\supset F}[(X,B)\in\mathcal E].
$$
Substituting $h(B)=1+c(X)$ in (3), then using the end-deletion
identity again, gives
$$
 \sum_{\substack{D,F\ {\rm deficient}\\X\supset D}}
          r(X,F) A_5(D,F) \big(1+c(X)+t(D,F)\big).              \tag{5}
$$
For full $F$ with $A_5(D,F)=1$ the coefficient $r(X,F)$
vanishes by the incidence condition. This explains the restriction
in (5). If zeros at size six are unrestricted, the pairs with
$r(X,F)=1$ form a graph of even degrees for every fixed $X$,
supported entirely on deficient pairs. Each contributing $B$
adds the three edges of a triangle.

## Use with the ordinary coloring

For the [coupled version](five-palettes.md#coupling-to-the-ordinary-coloring)
take the specified boundaries to be those with $P(X)=P(B)=O\setminus C$.
If (2) always vanishes for each $C$, choose the simultaneous
paths and fill the other boundaries with an extra ordinary
name as there. Only the rainbow pair remains. Thus in the
absence of that pair there must be an entire subcollection
satisfying the incidence condition with odd (2). One may
use the [case of three disjoint triples](five-bridges.md#theorem)
first, so the four-set graph for this subcollection is bipartite.
The computation here does not settle whether such odd
subcollections are possible.
