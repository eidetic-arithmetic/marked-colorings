# Two repeated names at a pair of outside points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A forbidden pattern for any support

Suppose $5+W$ names supply $1+e(S)$ on the five-sets of fourteen
points with nonnegative integral point weights of sum $W$. Let
$D$ consist of eight **ordinary** points seeing four names $C$
after choosing one name at each ordinary site. Put $O$ equal to
the six remaining points. In this section all six may be marked.

Keep just the chosen names at ordinary sites.
Every nine points $B$ use at most $4+e(B)$ names by the demand
on the opposite site. Thus at every site with at least four
points in $D$ we can choose a name in $C$, since it fits in a
nine-set containing $D$ and no further marks. Keep one such
choice on each of these sites. On the other sites record one
name in $C$ when possible and $*$ otherwise. At ordinary sites
this simply records the chosen name or collapses it to $*$.

For a pair $R\subset O$ and each $v\in D$ record the symbol on
$$
                       (O-R)\cup\{v\}.
$$
In this word let $W_R$ be the positions of $*$. For each letter
$c\in C$ its **block** is the set of positions assigned $c$.
Every site in $D\cup R$ using $c$ must contain its whole block by
disjointness. Thus blocks have size at most five. At most three
are nonempty, since deleting one point per block from four
nonempty blocks leaves four points which with either point in
$R$ could use no name in $C$.

**If two blocks have size at least two, no third block is nonempty.**
In fact we only need the block condition on sites with exactly one
point of $R$. Choose a pair in each large block and $w$ in a
third block. From the three unused points of $D$ take one more
pair and a point $z$. Together with $R$ this makes four pairs
outside $w,z$. For every transversal $T$ taking one point of each
pair, $T+z$ cannot use either repeated letter or the third letter.
It uses the fourth. Then $T+w$ must use the third letter since
the opposite transversal with $z$ uses the fourth.

Delete $w,z$. Every remaining five-set taking at most one point
of each of the four pairs is disjoint from both $T+w$ and $T+z$
for a suitable $T$. Thus two names are unavailable to all such
five-sets. Complete the matching on the remaining twelve points.
Only $W+3$ names remain while the [matching theorem](matching-cube.md#theorem)
requires $W+4$. This proves the assertion.

Consequently a full word (no $*$) has block sizes **53 or 44**.
Even seven named positions have only the possibilities **511,
52 or 43**, with the other position unrestricted.

## A word on seven positions

Now all weights are supported on three designated points $X$ of
$O$. Write $H=O-X$ for the other three. Call sites with symbol
$*$ exceptions. Choose just one name on ordinary sites, using
the selected names on $D$. On the marked sites the recording of
one symbol leaves the actual palettes in force. In particular
two disjoint exceptions cannot together contain $X$. They would
need at least $W+2$ different names outside $C$. It follows
that an exception taking exactly a pair $R$ outside $D$ must
contain **every position of $W_R$**.

In every cyclic ordering there are two disjoint stable exceptions.
Otherwise color the stable sets using the four recorded names and
a common fifth for the exceptions, contradicting Schrijver's
theorem. Put the three points of $H$ consecutively, in order
$a,b,c$. If one exception of the disjoint pair is ordinary, it
takes $a,c$ and neither neighbor just outside this path. Otherwise
each exception has one mark, and each uses at least one point of
$H$. If they split $H$ two and one the singleton is $b$. If
both take just one point then one of the singletons is in
$\{a,b\}$. The same statement holds with $\{b,c\}$.

**Either all three words on pairs of $H$ are full, or some
$R=\{h,i\}$ with $h\in H$, $i\in X$ has $|W_R|\le1$.**
To prove this choose $w\in W_{\{a,c\}}$ and prescribe the path
$w,a,b,c$. No stable ordinary exception is possible. It would
need both $w$ and $a$. To exclude both marked exceptions it is
enough to exclude the six singleton choices
$\{a,i\},\{b,i\}$, $i\in X$.

Suppose for each of these choices we can pick two compulsory
positions from its $W_R$. For each $i$ write $A_i,B_i$ for
the pairs picked for $a,b$ respectively. We can prescribe an
edge in each of the six triples
$$
              A_i\cup\{i\},\qquad B_i\cup\{i\},
$$
omitting the first requirement when $w\in A_i$, so that the
result together with $w,a,b,c$ is a linear forest. This excludes
every singleton choice in a cyclic extension. In the omitted
case the edge $wa$ already excludes it.

Here is the small finite check for this last prescription.
[six_triples.py](six_triples.py) numbers $w$ by 0 and sorts each
pair, taking the rows $(A_i,B_i)$ in nondecreasing order. The
first appearances of the other seven ordinary points of $D$ in
this list must be consecutive from 1 in a lexicographically
least labeling. These tests may keep extra representatives.
Replace the initial path by one edge from 0 to a dummy vertex
and try each edge of each unhit triple in turn. Reject an edge
at a vertex of degree two or between two already connected
vertices. This tests exactly the required linear forest.
Run `leancap-run python3 -B six_triples.py`. All 148,873 rows
admit the prescription. Thus in the three-mark problem it suffices
to test the two full words in the first case and the three
seven-position words in the second.
