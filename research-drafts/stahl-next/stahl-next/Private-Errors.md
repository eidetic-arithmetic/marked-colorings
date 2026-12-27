# Making the rare errors private in all comparisons at once

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The fifth unit](Five-Unit-Copies.md#the-third-distance) ·
[The exceptional distances](Three-Lost-Units.md#result) ·
[The typical assignment](Typical-Assignment.md#the-result)

## The interval for all good pairs

Consider a sequence of monotone complementary extensions of
marked savings at demand $1+e(S)$ on $KG(2n,n-1)$. Equalize
the weights to $s$. Suppose the first distance $t$ at which
$E\ge5$ satisfies
$$
                     t/\sqrt{n\log(2n)}\longrightarrow\infty .
$$
Use the [typical assignment](Typical-Assignment.md#the-result).
Here $T(X)$ is the set of errors on names retained at their
owners, $H(X)$ the other readings and $\sigma_i$ the shortages.
With $s_i(X,Y)=1-2[i\in X\triangle Y]$ the excess is
$$
 E(X,Y)=d_H(H(X),H(Y))-\sum_{i\in X\triangle Y}\sigma_i+
              \sum_{a\in T(X)\triangle T(Y)}s_{i(a)}(X,Y).      \tag{1}
$$
An absolute constant $C\ge1$ bounds the length of $H$ and
$\sum\sigma_i$, and bounds $|T(X)|$ outside a set of measure
smaller than any fixed inverse polynomial. Take $C$ integral.

For **any fixed** $D,L\ge1$, for all sufficiently large $n$
there is a complement-invariant set of good vertices of
measure at least $1-n^{-D}$. At every good vertex split
$$
            T(X)=F(X)\sqcup U(X)
$$
invariantly under complementation. There is a single pool of
at most $n^{O_{C,D,L}(1)}$ names containing all $F(X)$.
Each individual name in any $U(X)$ occurs as an error on
at most a fraction $n^{-L}$ of the **whole** middle layer.
Call $U(X)$ the private errors.

For **every pair** of good vertices $X,Y$, including coincident
vertices, and **each** of
$$
                  V=U(X),\quad U(Y),\quad U(X)\cup U(Y),
$$
we have
$$
  \boxed{-1\le E(X,Y)+2\!\!\!
               \sum_{a\in T(X)\cap T(Y)\cap V}s_{i(a)}(X,Y)
                  \le4.}                                       \tag{2}
$$
Thus one may replace the private errors at either or both
vertices by fresh names on the same owners, distinct at the
two ends. The formula concerns their signed contribution to
distance. It does not assert that these replacements define
a new coloring.

At $X=Y$ we get **$|U(X)|\le2$**. At a deficit $E(X,Y)\le-2$,
there must be a stationary shared error private at $X$, and
a stationary shared error private at $Y$. They may be the same
name. If $E\le-4$, both vertices must have two private errors,
both shared and stationary at the respective end. This excludes
any deficit greater than five on the good set.

The result holds more generally for any labels with (1) and
the stated bounds on $C$ and exceptional measure, provided
$H(X^c)$ is complementary to $H(X)$, $T(X^c)=T(X)$, and
$E\le4$ below $t$, $E\ge-1$ above $n-t$.

## Recording a vertex

Work on the middle layer with uniform probability. Let $G_0$
be the set where $|T|\le C$. For a name $a$ put
$$
        p_a=\Pr(X\in G_0,\ a\in T(X)).
$$
These probabilities sum to at most $C$. We will use $C+2$
increasing exponents $B_0,\ldots,B_{C+1}$, starting at
$B_0>L+1$. Each next exponent is a sufficiently large
constant in terms of $C,D$ and the preceding one.

For each $X\in G_0$ choose the first $j\in\{0,\ldots,C\}$
for which no $a\in T(X)$ has
$$
                     n^{-B_{j+1}}<p_a\le n^{-B_j}.
$$
Such a gap exists by counting. Take $F(X)$ to consist of
the names in $T(X)$ with $p_a>n^{-B_j}$ and $U(X)$ to be
the rest. This gives the pool and rarity assertions since
$\Pr(G_0^c)$ is smaller than every fixed inverse polynomial.
A name may be private in one profile and recorded in another.

Record the index $j$, the reading $H(X)$, the set $F(X)$
and the multiset of owners of $U(X)$. The active points of
this profile are all owners appearing in the two lists and
all points with a shortage. There are at most $2C$ of them.
We also allow recording membership in **any prescribed set
of at most $4C$ points**, including the identity of that set.

At level $j$ the total number of possible records, including
every choice of the last point set, is at most $n^{A_j}$
for some fixed $A_j$ depending only on $B_j,C$. Indeed at
most $Cn^{B_j}$ names can occur in $F$ and the multisets
have size at most $C$. Set
$$
            R_j=A_j+D+4,\qquad B_{j+1}>R_j+2.
$$
Discard all vertices in a record of measure below $n^{-R_j}$
for **any** of the allowed point sets. Their total measure
is at most $(C+1)n^{-D-4}$. We will still use whole record
classes in $G_0$ as sources of representatives.

## Many disjoint choices in one record

In each of the large record classes $B$ at level $j$ we
can choose $C+1$ subfamilies of measure at least $c_C\Pr(B)$
each, such that the unions of private names in the different
subfamilies are pairwise disjoint. If there are no private
errors in this record, use the entire class repeatedly.

Otherwise color the possible private names independently
and uniformly with $C+1$ colors. For each color take the
members with **all** their private names in that color.
Its expected relative measure in $B$ is at least
$(C+1)^{-C}$. The variance is at most the probability that
two independent members of $B$ share a private name, since
the indicators otherwise use disjoint randomness. For a
fixed first member that probability is at most
$$
                       C n^{-B_{j+1}}/\Pr(B)=o(1).
$$
Chebyshev's inequality and a union bound give all the
required subfamilies at once. Make these choices separately
for the polynomially many large classes. Consequently any
list of at most $C$ forbidden names can be avoided by all
private errors throughout one of the selected subfamilies.

## Choosing close and distant representatives

Outside a set of measure smaller than any fixed inverse
polynomial, **every** vertex sees each selected subfamily
at both distance less than $t$ and distance greater than
$n-t$. Indeed for a fixed subfamily let $f$ be distance
to it. Generate the uniform middle set by the first $n$
entries of a uniform permutation. Revealing the permutation
gives martingale differences bounded by one, since the
completions for any two choices of the next entry can be
coupled by one transposition. Thus either tail of $f$ about
its expectation is at most $\exp(-u^2/(4n))$ at deviation
$u$. The polynomial lower bound on $\Pr(f=0)$ gives
$\mathbb E f=O_{C,D,L}(\sqrt{n\log(2n)})$, taking the exponents
above fixed in terms of $C,D,L$. Apply the upper tail also
at the complement and take the union bound over all
subfamilies. Call this simultaneous property visibility.
Keep the visible, undiscarded members of $G_0$, intersecting
also with the complements of that set. This gives the
asserted good set for all sufficiently large $n$.

Fix good $X,Y$. In both records prescribe the union of their
active points with the actual membership at the respective
vertex. To erase just $U(Y)$, choose a subfamily of the
record of $Y$ avoiding $T(X)$ in its private names. Visibility
at $X$ gives a close representative and a distant one there.
In (1) with either representative, all terms agree with those
for $X,Y$ except for removing identifications involving
$U(Y)$. The multiset of owners preserves the total signed
contribution of their individual occurrences. The resulting
value is exactly the middle expression of (2) for $V=U(Y)$.
The two distance bounds give the two sides of (2).
Interchange the roles for $V=U(X)$.

For both ends first take a subfamily of the record of $X$
avoiding $F(Y)$ in its private names. It has polynomial
measure, so it contains a visible member $X'$. Now take
a subfamily of the record of $Y$ avoiding all of $T(X')$
in its private names. Compare $X'$ with close and distant
representatives there. Only coincidences of names in
$F(X)\cap F(Y)$ remain. This proves (2) for the union too.

The point sets prescribed in the records ensure the same
sign in (1) for every owner, even after moving both vertices.
The choices of representatives need not be consistent across
comparisons. All three inequalities are simultaneous statements
about the **original** vertices and the one fixed splitting
of their errors.

## A common cutoff for any bounded number of vertices

Fix any positive integer $k$. On the **same good set** one
can additionally arrange that, after seeing any $k$ good
vertices, their splittings can be chosen with a common
threshold for $p_a$. Thus throughout such a list a name
shared by two vertices is either recorded at both or private
at both. All the interval tests above apply simultaneously
to these choices.

Use $kC+1$ gaps and form the records at **every** available
gap at each vertex, including all the choices of prescribed
points. Within one level they are still disjoint for each
fixed choice of points before specifying the membership.
The same upper bound on their number and the same union
bounds apply with $kC+1$ levels. The visibility property
proves (2) for any two allowed choices, even at different
levels. Among the $k$ chosen sets at most $kC$ probabilities
can occupy gaps, leaving a common choice. A fixed invariant
splitting for all good vertices is still available by taking
the first gap.

One can also take the good set to have measure at least
$1-\exp(-c_k t^2/n)$ and every private name to have error
probability at most $\exp(-c_k t^2/n)$, allowing a recorded
pool of size $\exp(O_k(t^2/n))$ in place of the polynomial
pool. Here $c_k>0$ is absolute for fixed $k$ and the
assignment is that of the marked application.

Indeed in the proof put $Q=\exp(\eta t^2/n)$, with $\eta>0$
sufficiently small in terms of $k,C$ and the constant in
the typical assignment. Use powers of $Q$ in place of
powers of $n$ in the record counts, gap thresholds and
discard tests, taking $D=L=2$. We have $Q\ge n$ eventually.
Fix the exponents first, since the counts use only this
last inequality. The exceptional measure for $G_0$ is
at most $Q^{-3}$ on reducing $\eta$. For a selected
subfamily of measure at least $c_C Q^{-R_j}$ the expected
distance is at most
$2\sqrt{n(R_j\log Q+\log(1/c_C))}$, at most $t/2$ after
reducing $\eta$. Failure of visibility for that family
then has probability at most $2\exp(-t^2/(16n))$.
A final reduction of $\eta$ absorbs all the record counts
and leaves exceptional probability $O(Q^{-2})$. This gives
the asserted exponential estimates.
