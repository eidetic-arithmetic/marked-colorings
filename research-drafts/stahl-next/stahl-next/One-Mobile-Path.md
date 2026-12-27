# A single mobile error on an increasing path

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[Frequent owners](Frequent-Owners.md#a-bounded-list-of-exceptions-outside-a-small-set-of-axes) ·
[The directed grid](Directed-Grid.md#the-directed-grid-lemma) ·
[Seven and eight extra labels](One-Moving-Axis.md#the-bound-at-seven-and-eight)

## Nine and ten extra labels

Give the axes of the $n$-cube nonnegative integral weights
$w_i$ and take $\sum_i w_i+\Delta$ binary labels opposite at
antipodes. Write $E$ for the label distance less the sum of
the weights of the moving axes. Suppose $E\le1$ on edges.
The first distance $r$ with $E\ge\Delta$ satisfies
$$
               \boxed{r\ll\sqrt{n\log(2n)}\qquad(\Delta=9,10).} \tag{1}
$$
The same bound holds on the middle layer with integral point
weights by restricting to a matching cube, adding the pair
weights. The proof also covers all smaller fixed $\Delta\ge3$.

The [seven and eight argument](One-Moving-Axis.md#why-a-rare-name-remains-after-projection)
projects away the mobile error and proves that a rare name
remains. Here we **keep the mobile name if needed**. A path
on which every chosen name is different has few changes in
the sign of the mobile error. With the sign fixed, replacing
the mobile error twice in succession is ruled out by the
other route around a square.

## Two comparisons with no rare static error

Suppose (1) fails along a sequence with
$r/\sqrt{n\log(2n)}\to\infty$. Use the
[typical assignment](Typical-Grid.md#a-typical-assignment-for-arbitrary-cubes).
Fix an integer $M\ge1$ bounding the size of the error set $T$
at regular vertices, the length of the remaining readings $H$
and the number of shortages. Put $b=6M+6$. By
[frequent owners](Frequent-Owners.md#a-bounded-list-of-exceptions-outside-a-small-set-of-axes),
a polylogarithmic set $K$ of axes includes all shortages
and leaves **at most one error outside** at regular vertices
apart from exceptional measure at most $n^{-2b-6}$. Indeed
$\lfloor(\Delta-1)/2\rfloor\le4$. Call the regular vertices
satisfying the conclusion good. The irregular measure is
smaller than every fixed inverse polynomial.

Freeze $K$ so that the good set occupies at least a fraction
$1-2n^{-2b-6}$ of the resulting $m$-cube, where
$m=n-|K|\sim n$. All subsequent probabilities are within this
face. Write $S=(H,T_K)$ for the static word with errors owned
in $K$ and write $D=T-T_K$ for the mobile set, empty or a
singleton. On good vertices we have
$$
 E(x,y)=d_H(S(x),S(y))+
   \sum_{a\in D(x)\triangle D(y)}(1-2[x_{i(a)}\ne y_{i(a)}])
                                                               \tag{2}
$$
by the [excess formula](Frequent-Owners.md#a-bounded-list-of-exceptions-outside-a-small-set-of-axes).
Here $i(a)$ denotes the owner of name $a$.

Call an error name rare if its probability of occurrence at
a good vertex is at most $n^{-C}$, with $C=20b(b+1)$.
There are at most $Mn^C$ other names. Any full word $(S,D)$
has a good class of diameter at most $n-r\le m-r/2$, since
equal words imply zero excess and above distance $n-r$ the
excess is positive by complementation. Consequently the
[class estimate](Rare-Error-Entropy.md#classes-of-small-diameter)
bounds the proportion of good vertices without any rare name by
$$
        2^M(1+Mn^C)^M\exp(-r^2/(8n)).
$$
This is smaller than every fixed inverse polynomial.

Call a good vertex with no rare static error but a rare
mobile error a vertex of type $A$. After discarding another
fraction $o(n^{-b})$, any two remaining vertices $x,y$ of
type $A$ satisfy the following rules.

* If at least one of their mobile owners moves between them,
  then $d_H(S(x),S(y))\ge1$.
* If their mobile owners are distinct and both move, then
  $d_H(S(x),S(y))\ge3$.

Indeed, record the static word and the mobile owner. Allow
also the recording of the identities and actual bits of
any two axes of the face. There are polynomially many records,
say at most $n^P$, since all names in $T_K$ at type $A$ are
nonrare. Discard from consideration every vertex of type $A$
in any such record having measure below $n^{-P-b-3}$.

For the two vertices in question prescribe both owners in
both records, using just one if they coincide. Each of these
two record classes has polynomial measure in the face. They
have representatives at distance greater than $n-r$.
Indeed the distance to the first class on the $m$-cube has
expectation $O(\sqrt{m\log(2n)})$ by bounded differences and
its probability of zero. Its upper tail at $r/2$ is smaller
than the measure of the opposite of the second class.
Reflecting back gives the claim since $|K|=o(r)$.

On this pair of representatives the excess is at least one.
If a mobile owner moves, the mobile contribution in (2) is
at most zero, even if the two names now coincide. With two
different moving owners it is exactly $-2$. The static words
and both movement tests persist. This proves the rules.

## Selecting one name

Use the [random grid](Directed-Grid.md#charging-changes-of-mobile-errors)
with $b$ directions and $L=\lfloor m/(4b)\rfloor$ steps in
each. We can require all vertices to be good, to carry some
rare name and to survive the record tests. Moreover no rare
name occurs on opposite sides. Indeed the excluded measure
is $o(n^{-b})$ and for a specified opposite-side pair the
[noise estimate](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions)
bounds the probability of a shared rare name by
$(m+1)M n^{-C/(5b)}$, using occurrences on the good set
and conditioning on the modal distance. This permits the
union bound over $O_b(n^{2b})$ pairs.

At every vertex choose the first rare static error in a
fixed order if there is one. Otherwise the vertex has type
$A$ and we choose its mobile error. By
[triangulating the grid](Directed-Grid.md#counting-the-names-on-one-increasing-path)
there is an increasing path of length $b$ across one unit
box on which the $b+1$ chosen names are all distinct. We
derive a contradiction using this path and alternate middle
vertices on its squares.

Write $p=0$ for an empty mobile set, $p=1$ for a mobile
owner whose axis has yet to be flipped, $p=-1$ for one
already flipped. An unused axis may be counted as yet to
be flipped. On every increasing edge
$$
              d_H(S(x),S(y))+p(y)-p(x)\le1                    \tag{3}
$$
by [the directed estimate](Directed-Grid.md#charging-changes-of-mobile-errors).

On the chosen path each edge has static distance at least
one. This follows from the selection rule unless both ends
have type $A$. In that case the two distinct mobile errors
would cost two if neither owner moved. Apply (2), the edge
bound and the first comparison above. Thus $p$ never increases.
Divide the path into at most three consecutive blocks of
vertices with constant $p$. Every edge within a block has
static distance exactly one.

## The other route around a square

In a block of sign $-1$ any change of the mobile name
requires the new name to be owned by the axis of the step.
Indeed the old owner is already past, and two distinct
stationary mobile names are impossible in (2). Hence on
any subpath with distinct mobile names at its ends the
last change leaves the final owner on an axis flipped in
the subpath. If the two ends have type $A$, their static
words must therefore differ.

Two successive occurrences of type $A$ within the block
must be adjacent. If they have $l$ intervening vertices,
their $l$ distinct selected static names are absent at both
ends. Their introduction and removal require at least $2l$
changes in $l+1$ unit static steps. This gives $l\le1$.
Equality would use both steps on the one intervening name
and give equal static words at the ends, which was excluded.

Now suppose three consecutive vertices $x,y,w$ have type
$A$. Write $i,j$ for the two steps, and let $z$ be the
other middle vertex, reached from $x$ by $j$. The mobile
owners at $y,w$ are respectively $i,j$. The static words
at $x,w$ differ and hence are at distance two by the two
unit steps. Applying (3) around the alternate route gives
total static distance at most two. Thus $S(z)$ lies on a
shortest path between these words and has no rare static
error. In particular $z$ has type $A$.

On $xz$ the mobile owner of $x$ is stationary and on $zw$
the mobile owner of $w$ is stationary. In each case the
mobile contribution is nonnegative by (2), so each static
distance is at most one and therefore exactly one. By (3)
$p(z)=-1$. On the increasing step from $z$ to $w$ the
mobile name cannot change, since the owner at $w$ is $j$
and this step flips $i$. Thus the mobile owners at $y,z$
are $i,j$ and both move between these vertices. Their static
distance is at most two via $x$, contradicting the second
comparison.

The same argument applies to a block of sign $+1$ by
reading the grid backwards and negating $p$, including the
sign for unused axes. Thus each nonzero block has at most
two vertices of type $A$, and if two they are consecutive.

## Counting the remaining vertices

A block without type $A$ has at most $2M$ vertices. Indeed
its $l$ selected static names are distinct. All but at most
$M$ have to be introduced and all but at most $M$ have to
be removed. Hence $2l-2M\le l-1$. This applies in particular
to a block of sign zero.

In a block containing type $A$, the $l$ selected static
names before its first such vertex all have to be removed,
and at least $l-M$ must first be introduced. Thus
$2l-M\le l$ and $l\le M$. The same holds after the last
such vertex. Each block therefore has at most $2M+2$
vertices. The whole path has at most $6M+6=b$ vertices,
contradicting the required $b+1$. This proves (1).
