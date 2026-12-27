# A small set of owners for all but a few vertices

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Typical assignments](Typical-Grid.md#a-typical-assignment-for-arbitrary-cubes) ·
[The grid lemma](Rare-Name-Grid.md#a-grid-lemma) ·
[Private errors](Private-Errors.md#the-interval-for-all-good-pairs)

## Five and six extra labels

Give each axis of the $n$-cube a nonnegative integral weight
$w_i$. Take $\sum w_i+\Delta$ binary labels opposite at
antipodes and write $E$ for their Hamming distance less the
weight of the moving axes. Assume $E\le1$ on edges and let
$r$ be the first distance with $E\ge\Delta$. Then
$$
               \boxed{r\ll\sqrt{n\log(2n)}
                          \qquad(\Delta=5,6).}                 \tag{1}
$$
The weights are arbitrary. Restriction to a matching cube
gives the same conclusion on the middle layer with point
weights, adding the two weights in each pair. The
[three-label](Growing-Faces.md#the-bound) and
[four-label](Three-Diameter-Faces.md#four-extra-labels)
bounds save a logarithmic factor. Here $\Delta$ is the
number of extra labels. In the marked saving with **three**
extra labels the [third threshold](Five-Unit-Copies.md#the-third-distance)
asks a different question.

We bypass damaged edges by finding a polylogarithmic list
of axes supporting **all errors** except on a set smaller
than any prescribed inverse polynomial. This part does not
use the edge bound. It uses two independent corners, each
specifying the bits it wants the other to have on a short
list **chosen by that corner**. The two requirements can
hold together if no axis is chosen too often.

## Simultaneous requests for bits

Fix constants $M,B$. Let $A$ be a subset of the $n$-cube of
measure at least $n^{-B}$. Each $x\in A$ has a list of axes
$J(x)$ of size at most $M$. At each listed axis it requests
a prescribed bit from the other vertex. Also let $P(x)$ be
a set of at most $M$ names. For some $\eta=\eta(M,B)>0$
suppose, under the uniform law of $A$,
$$
 \max_i\Pr(i\in J(X))\le\frac{\eta}{\log(2n)},\qquad
 \max_a\Pr(a\in P(X))\le\eta .                                \tag{2}
$$
For independent uniform $X,Y$ from $A$ there is a probability
bounded below in terms of $M$ that

* $X,Y$ each meet the other's requests,
* $J(X),J(Y)$ are disjoint and $P(X),P(Y)$ are disjoint.

All claims here and below may take $n$ sufficiently large in
terms of the fixed parameters.

First, for any set $S$ of measure at least $n^{-B'}$, project
a uniform member of $S$ onto $J(X)$ for independent $X$ from
$A$. The mean relative entropy against the uniform law on the
selected bits is at most
$$
                     \frac{\eta}{\log(2n)} B'\log n.            \tag{3}
$$
Indeed reveal all the bits of the member of $S$ in fixed
order. The sum of the deficiencies of conditional entropy
from $\log 2$ is $\log(1/\Pr(S))$. On a fixed selection the
deficiency at each selected bit can only decrease since
one conditions on fewer earlier bits. Average using (2).
Consequently the mean total variation distance is at most
$\sqrt{\eta B'/2}$ by Pinsker's inequality.

Write $p=2^{-M}$. Taking $S=A$ first gives probability at
least $3p/4$ of meeting the requests of $Y$ at $X$, for
$\eta$ small enough. Now group $Y$ by $J(Y)$ and the
requested bits. The groups of whole-cube measure below
$n^{-B-M-2}$ have total relative measure $o(1)$ since
there are $O_M(n^M)$ groups. For any other group $S$,
whether $X$ meets the requests of $Y$ depends only on $X$
and this group. Thus the probability of **both** successes
conditional on $Y\in S$ is at least
$$
          p\,\Pr(X\text{ meets the requests of }S)
                          -\sqrt{\eta(B+M+2)/2} ,
$$
by (3), still averaging the error over the original
distribution of $X$. Averaging over groups gives probability
at least $p^2/2$ for sufficiently small $\eta$. Subtract
at most $M\eta/\log(2n)+M\eta$ for the two intersections
by independence. This proves the claim.

### From two corners to two large families

Suppose the requests are for the actual bits on $J(x)$
or for their opposites. There exist two families $A_1,A_2$
each of measure at least $n^{-O_{M,B}(1)}$ such that **all**
cross pairs meet the requirements.

Indeed partition each vertex by $J$ and its assignment on $J$,
and the bits requested. There are polynomially many pairs
of parts. Keep one with a polynomial product measure of
successful pairs. In those two parts fix also the actual
bits on the opposite lists as required, so all requests
are automatic and the lists are disjoint. Color names
independently red or blue. Keep the vertices on the first
side with $P$ all red, on the second with $P$ all blue.
Each successful pair survives with probability at least
$2^{-2M}$. Some choice thus retains a rectangle of the
claimed size.

If $r/\sqrt{n\log(2n)}\to\infty$, this gives both a pair
at distance less than $r$ and a pair at distance greater
than $n-r$. Indeed the distance to a set of polynomial
measure has expectation $O(\sqrt{n\log(2n)})$ by bounded
differences and its zero probability. Apply the upper tail
also with the opposite of the second family.

## A bounded list of exceptions outside a small set of axes

Fix $\Delta\ge3$ and suppose along a sequence
$r/\sqrt{n\log(2n)}\to\infty$. Let $b=\lfloor(\Delta-1)/2\rfloor$.
Use the [typical assignment](Typical-Grid.md#a-typical-assignment-for-arbitrary-cubes)
with this threshold. There are at most $M$ short axes, at
most $M$ remaining labels with reading $H$, and at most $M$
errors $T(x)$ of the retained predictions at each regular $x$.
Here $M$ is fixed in terms of $\Delta$ and the irregular
fraction is smaller than any fixed inverse polynomial. Write
$\sigma_i$ for the shortages, $i(a)$ for the owner of name $a$.
For moving axes $I$ the formula is
$$
 E(x,y)=d_H(H(x),H(y))-\sum_{i\in I}\sigma_i+
       \sum_{a\in T(x)\triangle T(y)}(1-2[i(a)\in I]).         \tag{4}
$$

**For every fixed $D>0$ there is a set $K$ of
$(\log(2n))^{O_\Delta(1)}$ axes** including the short axes,
such that outside measure $n^{-D}$ every vertex has at most
$\lfloor(b-1)/2\rfloor$ errors owned outside $K$. The implicit
factor in the size of $K$ can depend on $D$.

In fact we partition the good vertices into polylogarithmically
many classes with a list $Q_0$ of errors common to the whole
class and owned in $K$. Let $u$ count the errors outside
$Q_0$ with owner in $K$, and $v$ count those owned outside $K$.
At every good vertex
$$
                          v+1\le u,\qquad u+v\le b.             \tag{5}
$$
The axis set $K$ is common to all classes. The names in
$Q_0$ can depend on the class.

### Extracting a frequent axis or name

Partition regular vertices by $H$, the size of $T$ and the
bits at all short axes. In a current class keep a list $K_0$
of axes on which the bits are fixed, starting with the short
axes. Keep also a list $Q_0$ of names in $T$ throughout
the class, starting empty, with owners in $K_0$. For each
vertex set
$$
           P=T-Q_0,\qquad J=\{i(a):a\in P\}-K_0 .
$$
Use the local counts $u,v$ of the members of $P$ with owners
in and out of $K_0$, splitting the class to fix these counts.

In a class of measure at least $n^{-D-2}$, suppose every
name occurs in $P$ with conditional probability at most
$\eta$ and every axis occurs in $J$ with conditional
probability at most $\eta/\log(2n)$. Take $\eta$ from (2)
with $B=D+2$. Ask for identical bits on $J$. The close pair
supplied above has all error owners stationary and disjoint
$P$ lists, hence $E=2(u+v)\le\Delta-1$. Ask instead for
opposite bits on $J$. Use the distant pair, on which the
owners in $K_0$ are stationary and all others in the two
lists move. Then $E=2(u-v)\ge1$ by complementation.
This proves the local version of (5).

### Keeping the total list small

Discard classes of measure below $n^{-D-2}$. In a remaining
class where both probability bounds hold stop, with the
local inequalities just proved. Otherwise test membership
of a violating name in $P$ or of a violating axis in $J$.
On a negative answer keep the lists unchanged. On a positive
answer add the new axis to $K_0$, or add the new name to
$Q_0$ together with its owner to $K_0$ if needed. Split
by the bit on each newly added axis and update the counts,
splitting by their new values.

On every branch at most $2M$ tests can be positive. Each
records a new error name or a new owner of an actual error,
and these remain present for the whole branch. Each negative
answer reduces the class measure by a factor at most
$1-\eta/\log(2n)$. Thus branch length is $O_{D,M}(\log^2(2n))$.
The number of nodes is polylogarithmic, by specifying the
positions of the at most $2M$ positive answers and the
boundedly many refinements there and at the root. All
discarded mass is $o(n^{-D})$.

Take the union $K$ of all the axis lists. Enlarging an axis
list just moves errors from $v$ to $u$, preserving (5)
with the current $Q_0$. This proves the assertion.

## A grid with every owner frozen

Suppose (1) fails along a sequence. Here $b=2$, so (5)
gives $v=0$. Use $D=12$. Fix the bits on $K$ so at least
a fraction $1-n^{-12}$ of the remaining $m=n-|K|$ dimensional
cube is good. In particular $|K|=o(r)$ and $m\sim n$.
On a pair of good vertices of this face all shortages and
error owners are stationary. By (4) the excess is exactly
the distance of the two words $(H,T)$, even on a long pair.

Use probabilities **within this face** from now on. Any
one word on the good set has a class of diameter at most
$n-r\le m-r/2$, since above $n-r$ the excess is positive.
The [diameter estimate](Rare-Error-Entropy.md#classes-of-small-diameter)
thus bounds its measure by $\exp(-h/8)$, where $h=r^2/n$.
This avoids paying for all possible settings of the frozen
bits.

Take $Q$ the union of all the lists $Q_0$. Set
$\lambda=h/(32M)$ and let $R(x)$ consist of all the
members of $T(x)-Q$ whose probability of occurring as
an error at a good vertex is at most $e^{-\lambda}$.
Use the empty set at a bad vertex. By (5),
$|R|\le2$. There are at most $Me^\lambda$ more frequent
names. Thus the measure of good vertices with $R$ empty
is at most
$$
         2^M(1+|Q|+Me^\lambda)^M \exp(-h/8)
                          =\exp(-\Omega(h)).
$$
Here $h/\log(2n)\to\infty$. On each edge with good endpoints
the two sets $R$ differ in at most one bit, by (4) and
the edge hypothesis.

Apply the [random grid construction](Rare-Name-Grid.md#a-random-grid-inside-the-input-cube)
inside this face. Use two disjoint ordered blocks of length
$L=\lceil 20m\log(2n)/\lambda\rceil=o(m)$, sampled by a
uniform permutation, and flip their prefixes from a uniform
start. Each vertex is uniform. With probability $1-o(1)$
all $(L+1)^2$ vertices are good and have nonempty $R$.
At opposite sides the two inputs are uniform at a prescribed
distance $j$ between $L$ and $2L$. This law is independent
bit noise of rate $j/m$ conditioned on its modal distance.
By [the noise inequality](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions)
the chance of sharing a name in $R$ is at most
$$
                2(m+1)e^{-L\lambda/m}.
$$
Indeed sum over the names using $\mathbb E|R|\le2$, then
pay the factor $m+1$ for conditioning. Even after summing
over all pairs this tends to zero. The resulting square
contradicts the [grid lemma](Rare-Name-Grid.md#a-grid-lemma).
This proves (1).

At seven and eight extra labels the local inequalities (5)
allow just one error on an axis outside $K$, and require
at least two variable errors on axes in $K$ wherever that
happens. The [one moving axis argument](One-Moving-Axis.md#the-bound-at-seven-and-eight)
handles both counts.
