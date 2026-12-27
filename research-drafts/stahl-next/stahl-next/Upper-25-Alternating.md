# Seven alternating points with a single mark

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $n\ge13$ points, of which one, $v$, is marked. Prescribe
pairwise disjoint blocks on the $N=n-1$ ordinary points, leaving
any number of points free. Each block is ordinary or is a marked
trace. The forbidden sets are the ordinary blocks and the marked
traces extended by $v$. Suppose either of the following holds.

* Ordinary blocks have size at least three and marked traces size
  at least two.
* One ordinary block is a pair, all other ordinary blocks have
  size at least four and marked traces have size at least three.

Give a five-set $S$ demand
$$
        \left(1+\mathbf1_{v\in S}
         -\#\{\text{forbidden sets contained in }S\}\right)_+ .
$$
With disjoint palettes on disjoint sites, **at least $n-7$ names**
are required. The first case includes the earlier
[one-column theorem](Upper-25-One-Column.md#theorem) and allows
arbitrarily many triples.

## Only the last alternating length matters

Suppose $b=n-8=N-7$ names suffice. Choose one name $f(S)$ on
every ordinary five-set containing no ordinary block. Call these
five-sets allowed and let $P(A)$ be the names chosen on allowed
sites avoiding $A$. A four-set $T$ of ordinary points which
contains no block, including no marked trace, has
$$
                         |P(T)|\le b-2,                     \tag{1}
$$
since $v+T$ needs two names.

Order the ordinary points with each block consecutive. Use the
[signed faces and dual cells](rainbow-pairs.md#signed-faces-and-alternating-words)
on the points over $\mathbb F_2$. Call a signed face $(A,B)$
relevant if it contains a subface of size seven alternating
between $A$ and $B$ in this order, starting with either sign.
**Only relevant faces need images.** Indeed they are closed under
taking larger faces. Give them chains $F(A,B)$ of dimension
$d=N-|A|-|B|$ in the signed complex on the $b$ names, sending
vertices to vertices, commuting with reversal, and satisfying
$$
             \partial F(A,B)=\sum_{\rho\gtrdot(A,B)}F(\rho)
                         \quad (d>0).                         \tag{2}
$$
In the [alternating-word count](rainbow-pairs.md#counting-interlacing-pairs)
the sum $x_d$ over faces of size $N-d$ alternating from positive
is then defined through $d=b$. For $1\le d\le b$ the relation
$\partial x_d=(1+\tau)x_{d-1}$ follows as usual. All immediate
enlargements in the boundary sum are relevant. Thus the parity
of the alternating simplices in $x_d$ counted in either sign
is unchanged, starting odd at $d=0$. This contradicts $x_b=0$
since the target has dimension $b-1$.

## Relevant faces without an allowed site

For an ordinary set $A$ put
$$
             h(A)=|A|-\sum_{\text{blocks }K\subseteq A}(|K|-1).
$$
An alternating subface can use at most $h(A)$ points of $A$ since
each block is consecutive and a block contained in $A$ has no
points available to the other side. If $A$ contains no allowed five-set then
$$
                  h(A)\le |A|-c(A)\le4,
$$
where $c(A)$ counts the ordinary blocks contained in $A$.
Indeed one deletion per such block suffices to avoid them all.
Call $4-h(A)$ the deficit on such a side. It is at least the sum
of the following nonnegative charges.

* Each ordinary block contained in $A$ costs its size minus two.
* Each marked trace contained in $A$ costs its size minus one.

For a relevant face with neither side containing an allowed site,
the two deficits sum to at most one. Thus at most one ordinary
block is fully contained on either side in total. In the first
case of the theorem only one triple could be contained. In the
second only the one pair could be contained. Hence the possible
side sizes up to reversal are
$$
                           43,\quad44,\quad53,\quad54 .
$$
At least one of the two sides in a $44$ face contains no block
of either kind. In fact containing a block in a four-set costs
at least one in $4-h$. For the same reason in a $43$ face the
four-set contains no block. For a side $A$ of size five, let $Q$
be the ordinary block it contains. For any $x\in Q$, $A-x$
contains no block of either kind. A second ordinary block is
impossible, and any marked trace inside $A$ would exceed the
deficit allowance together with $Q$. In particular
$$
                         |P(A)|\le |P(A-x)|\le b-2.          \tag{3}
$$

## Constructing the images

Use positive vertices from $P(B)$ and negative vertices from
$P(A)$, never using opposite signs of one name in a simplex.
These permitted complexes shrink under enlargement of the face.
On a face having an allowed site in one side, label it by a
chosen name on such a site with the sign of its side. Make the
choices equivariantly. Map the subdivided dual cell by these
labels and take its image chain, dropping degenerate simplices.
Opposite signs in any flag arise from disjoint sites, so this is
permitted and satisfies (2).

For all other relevant faces work in increasing dual dimension.
The right side of (2) is a cycle, since all two-step enlargements
cancel. If $P(A)\ne P(B)$, cone it to a name available in just
one sign. Otherwise the permitted complex is the signed sphere
on the common names, so the cycle bounds unless their number is
$d$. Here $d\ge N-9\ge3$. The sizes $43,44,53$ have $d\ge b-1$,
and (1) or (3) on one side excludes equality.

For sizes $54$ take $|A|=5$ and $P(A)=P(B)=C$ with $|C|=d=b-2$.
All immediate enlargements have an allowed site, by the list
of possible sizes and relevance under enlargement. Fix $x\in Q$.
At the positive immediate enlargements choose the names of
$A-x+t$ for unused points $t$. These are allowed, since a second
ordinary block in $A+t$ would leave no allowed site there. The
[degree calculation](rainbow-pairs.md#both-sides-full) says a
nonzero boundary requires these names to exhaust $C$. Indeed the
boundary map is homotopic to the map given by the immediate sites
alone, since on every flag the old and new labels of opposite signs
come from disjoint sites. The latter map covers the positive facet
only if the positive labels exhaust $C$.

But $B+x$ is an allowed site. No ordinary block lies in $B$ and
$x$ cannot complete a block there. Its name belongs to
$P(A-x)=C$ by (3), and it misses every $A-x+t$. The boundary is
therefore zero. Choose all fillings in opposite pairs to obtain
(2), completing the contradiction.

## General rank

For $k\ge3$ and $n\ge2k+2$, the identical conditions on the blocks
give price at least **$n-2k+3$** on $k$-sets. Indeed put
$b=n-2k+2$ and retain the faces with alternating length at least
$N-b=2k-3$. Replace four by $k-1$ in (1) and in the definition
of the deficit. The two deficits still sum to at most one, so
the only possible side sizes are
$$
 (k-1,k-2),\quad(k-1,k-1),\quad(k,k-2),\quad(k,k-1).
$$
In the first two cases some $(k-1)$-side contains no block. In
the last two the $k$-side contains a unique ordinary block, with
a deletion meeting (1). Hence only the last case needs the degree
argument, and there $d=b-2\ge2$. The sites $A-x+t$ and $B+x$
give the same contradiction.
