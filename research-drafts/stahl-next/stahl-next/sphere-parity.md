# Reading a three-name obstruction on ordered triples

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The parity to test

Use [five marked points](five-squares.md#theorem), the ordinary
points $U$, their coloring $f$ and $p=|U|-8\ge1$. There are
$p+3$ names in $O$ outside the palette at the five marks.
Write $P(A)$ for the ordinary names off $A$ and $Y(A)$ for
the outside names on sites inside the marks and $A$ with at
least two ordinary points. Thus $Y(A)\cap P(A)=\varnothing$.

Keep any of the equivariant chains $F$ through size seven
[constructed here](five-squares.md#only-the-sphere-on-three-names-remains).
Work modulo two. At sizes five, six and seven these have dimensions
zero, one and two. At size five they have augmentation $A_5$,
the indicator of alternation of the five points. Write $A_6$
for the corresponding indicator on six points.

For $C\subset O$ of size three put $K=O\setminus C$. Use **all**
unordered rainbow pairs of disjoint four-sets $X,Y$ with
$$
              P(X)=P(Y)=K.                                      \tag{1}
$$
Here rainbow means that $f(X+u)=f(Y+u)$ at each of the $p$
points outside the pair, with these names all different. A
four-set in (1) need not use all of $C$ in its own list $Y(-)$.
For each pair let $z(X,Y)$ be the coefficient of the whole
two-sphere on $C$ in the sum of the eight incoming chains.
That sum is a cycle on the sphere, hence zero or the whole
sphere. In particular $z=0$ unless both lists are full.

**The number of pairs with $z=1$, summed over all $C$, is odd.**
Below we give a formula for the contribution of each $C$ using
only ordered triples and chains through size six.

### Why the links have odd total degree

Use the [map on flags omitting size eight](five-palettes.md#a-boundary-from-each-direction).
Extend over the omitted stars equivariantly through dimension
$m-2$, where $m=|U|$. This works by the homology of the target
sphere of dimension $m-2$, using augmentation in dimension zero.
On each top simplex of the subdivided source take the image
of its boundary. It is zero or the target top cycle.

The sum of these coefficients over one representative of
each antipodal pair of top simplices is one. Indeed on the
first $j$ ordinary points let $H_j$ be the sum of subdivided
facets with the last point positive. Its boundary for $j>1$
is $H_{j-1}$ plus its reverse. The image of $H_1$ has odd
augmentation. Count all alternating terms in the image of $H_j$
through $j=m-1$, in a fixed order of target symbols. By the
[end-deletion identity](rainbow-pairs.md#signed-faces-and-alternating-words)
the parity stays odd. Evaluating the cochain of alternation
starting positive on the image of $\partial H_m$ now gives one,
and it takes value one on the target top cycle. This proves
the assertion since $H_m$ chooses one of each pair and opposite
coefficients agree.

Instead take all top simplices in one star of each opposite
pair of stars, again one of each pair of simplices. Internal
facets cancel, giving the sum of link degrees. By
[reading the two factors](five-palettes.md#reading-the-two-factors)
only the pairs in (1) can give a nonzero degree. Conversely
there the upper factor is the top cycle on $K$, by the same
vertex map on the unused points, and the lower factor is the
join of the auxiliary top cycle with $z$ times the sphere on
$C$. This proves the odd total.

## The directed coefficient

Fix $C$ and choose **any** orientation of every pair in (1).
For disjoint triples $D,E$ write
$$
       r(D,E)=\sum_{X\supset D,\ Y\supset E}
                       [(X,Y)\text{ chosen}],\qquad
       s(D,E)=r(D,E)+r(E,D).                                   \tag{2}
$$
Use zero on nondisjoint arguments. The following properties
hold.

1. In either argument separately $r$ is a two-cycle. At every
   fixed pair the sum over triples containing it is zero, as
   each four-set contributes twice.
2. If $s(D,E)=1$, then **both** $P(D)$ and $P(E)$ strictly
   contain $K$. In particular both $Y(D),Y(E)$ are deficient.

For the second property, fix $X$ opposite $E$ and suppose it
admits a completion $Y=E+y$ in (1). The names on $X+v$ for
$v\notin X\cup E$ must be distinct with set $K$ on deleting
$y$. Thus there are at most two possible completions.
If $P(E)=K$, there are exactly two. The extra name at $X+y$
repeats the name at $X+u$ for exactly one other $u$. Now
$P(E+u)\subseteq K$ and
$f(E+u+y)=f(X+u)=f(X+y)$. For any other outside point $v$,
comparison with $X+w$ disjoint from $E+u+v$ forces the name
$f(X+v)$, using also $w=y$. Hence $E+u$ works and
$P(E+u)=K$. This is the [two-completion argument](rainbow-pairs.md#completing-a-partial-pair)
with just one local hypothesis. Summing at all $X\supset D$
proves the second property, and likewise with the sides
exchanged.

## A cochain on the octahedron

Order $C$ as $a<b<c$. On the edges of its signed sphere
put $\lambda=1$ exactly on
$$
    (+a,+c),\quad(-a,-c),\qquad
    (+i,-j)\quad(i<j).
$$
Its coboundary takes value one on the all-positive and
all-negative triangles and zero on the other six. Also
$\lambda+\lambda\circ\tau$ indicates the edges of opposite
signs, where $\tau$ reverses signs.

At a triple $D$ opposite a pair $B$ let $y(D,B)$ denote
the total coefficient at positive vertices of $F_{D,B}$.
For triples as in (2) with an extension in either orientation
define
$$
       h(D,E)=\lambda(F_{D,E})+
                 \sum_{B\subset E,\ |B|=2} y(D,B).             \tag{3}
$$
Then
$$
 \boxed{\displaystyle
    \sum_{\{X,Y\}\text{ in (1)}}z(X,Y)
          =\sum_{D,E}r(D,E)h(D,E),\qquad
    h(D,E)+h(E,D)=A_6(D,E).}                                   \tag{4}
$$
The right sum uses ordered triples. In particular, if $s=0$
the whole test for $C$ counts interlacing unordered pairs
of triples with $r=1$. When $s\ne0$ the only additional
terms involve **two deficient triples**.

### Proof of the first identity

For an oriented pair $(X,Y)$ count just the all-positive
triangle in the eight incoming faces. For a four-set $X$
opposite a triple $E$, let $u(X,E),v(X,E)$ be the all-positive
and all-negative coefficients of $F_{X,E}$. The contribution
is
$$
              \sum_{E\subset Y}u(X,E)+\sum_{D\subset X}v(Y,D)
$$
where subfaces have size three. In the total over orientations
we can replace this by
$$
              \sum_{E\subset Y}(u(X,E)+v(X,E)).
$$
Indeed the change counts $v(X,E)$ for **all** extensions of
$(X,E)$ in (1) disregarding orientation. A nonzero $v(X,E)$
requires $Y(E)=C$, so $P(E)=K$ and there are two extensions.

Now $u+v$ is $\lambda$ evaluated on the boundary of the
incoming two-chain. On summing over $E\subset Y$, each facet
with sizes four and two occurs twice. We are left with
$\lambda(F_{D,E})$ over the triples $D\subset X,E\subset Y$.
Adding the second term of (3) does not change the sum since
each pair of $Y$ again occurs twice. This proves the identity.

### Proof of the second identity

An edge has opposite signs just when its boundary has odd
positive coefficient. Thus evaluating $\lambda+\lambda\circ\tau$
on $F_{D,E}$ gives
$$
   \sum_{B\subset E} y(D,B)+
           \sum_{G\subset D}\big(A_5(E,G)+y(E,G)\big),
$$
where $B,G$ are pairs. The corrections in (3) cancel the
two sums of $y$. The remaining sum is $A_6(D,E)$, by the
[single-side deletion formula](two-name-parity.md#proof).

## Consequences of a symmetric coefficient

Suppose $s=0$ and the contribution in (4) is odd. Then
some ordered pair $(D,E)$ with $r=1$ can reach $(E,D)$
by changing one point on one side at a time, always with
$r=1$. Indeed, if impossible take one connected component
of ordered pairs from each orbit of two. Their union is still
a two-cycle separately in each argument, since all triples
containing a fixed pair at a fixed opposite triple belong
to the same component when present. Summing
$A_6(D,E)=\sum_{G\subset D}A_5(E,G)$ gives zero, contradicting
(4).

In this situation **every** such state has two rainbow pairs
witnessing it in opposite orientations. This holds for every
choice of orientations, since $s$ is independent of them.
In particular one can orient using any comparison of the
palettes on the two four-sets.
