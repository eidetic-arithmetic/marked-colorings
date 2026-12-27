# The first four units occur at sublinear distance

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[Two lost units nearby](Two-Unit-Deficit.md#the-theorem) ·
[Uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem) ·
[Restricted resampling](Restricted-Resampling.md#resampling-lemma)

## The theorem

Suppose a coloring of $KG(2n,n-1)$ with $W+3$ names meets
demands $1+e(S)$, with nonnegative integral point weights
of sum $W$. Take **any** monotone complementary extension
to the middle layer. Write $E$ for the excess of palette
distance over the sum of the weights on the symmetric
difference. Let $q$ be the first Johnson distance at which
$E\ge4$. Then
$$
                  \boxed{q\ll n^{2/3}\log^{1/3}(2n).}         \tag{1}
$$
The constant is absolute. Equivalently a **negative excess**
occurs at distance at least $n-O(n^{2/3}\log^{1/3}(2n))$,
by $E(X,Y^c)=3-E(X,Y)$. This is independent of the
[first distance of excess three](Growing-Faces.md#the-bound).

Add stars to equalize the weights to $s$, leaving $E$ unchanged.
The middle palettes now consist of $2sn+3$ binary labels,
opposite at complements, changing in at most $2s+1$ places
on an exchange. The proof uses the actual demand condition
only to supply many pairs of deficit at least two at bounded
distance. The rest works on a single matching cube.

## Many witnesses of the deficit

In the setting of the theorem, at least a fraction
$n^{-O(1)}$ of the middle sets $Y$ admit some $X$ with
$$
                     d(X,Y)\le2,\qquad E(X,Y)\le-2 .            \tag{2}
$$

Here are details of the localization of the
[two-unit deficit proof](Two-Unit-Deficit.md#the-theorem).
For any ordering of the $2n$ points, retain the closed
subcomplex of the four-skeleton consisting of faces maximizing
some score of degrees one through five on $S^4$, with all
their subfaces. It is complement invariant. As in
[central faces from scores](Four-Step-Faces.md#central-faces-from-scores),
the continuous equivariant map from $S^4$ lands in this
subcomplex. Indeed every face used for all sufficiently
small regularization parameters maximizes some unregularized
score, by passing to a subsequence on any fixed face.
Every vertex in it has at most five membership changes
along the ordering. Resolve ties by interpolation with a
small polynomial of degree at most four after subtracting
the threshold and use the root bound of five. Thus at most
$2\sum_{j=0}^5\binom{2n-1}j$ vertices occur.

Some endpoint in (2) is within distance 20 of a vertex of
this subcomplex. To check this, suppose there is none.
The two-unit proof then works unchanged on the subcomplex.
We detail the locality since the count uses more than
existence of a deficit somewhere.

* The [offset test](Defect-Fans.md#the-offsets) uses only
  a vertex and its neighbors, and their complements.
  Thus it gives the two offsets within distance 19. The
  classifications of edges and disjoint exchanges there
  apply wherever their vertices are in this region.
* The [lists and private defects](Two-Unit-Deficit.md#local-lists-and-private-defects)
  and the [source test](Two-Unit-Deficit.md#the-direction-supplied-by-a-private-defect)
  apply at centers within distance 15. In the list test
  all extensions of one lower clique are neighbors of
  the specified extension, the disjoint comparison at
  a defective entry uses its neighbors, and the capacity
  test uses also the three sets $R,U,V$, one further
  exchange. The source test uses entries at extensions
  of the clique and the lists just described there.
* The [column completion](Two-Unit-Deficit.md#completing-a-column-with-no-regular-row)
  applies within distance ten. It uses the same tests at
  a vertex and the extensions in its rows, and the sets
  obtained by two exchanges in the proof of the common
  extra name. This defines the signed labels on the
  subcomplex, using a single order and complementation.
* The [clique](Two-Unit-Deficit.md#labels-in-a-clique)
  and [three-label path](Two-Unit-Deficit.md#a-three-label-path-must-use-a-source)
  tests there are available. They use the previous rules
  at the displayed cliques and at cliques through their
  vertices (including the dual test at a shared or private
  low). All stay within the stated margins. The
  [four-face check](Two-Unit-Deficit.md#what-the-ten-vertex-check-uses)
  uses exactly these local conclusions.

The resulting equivariant chain map on the retained subcomplex
contradicts the [same sphere argument](Two-Unit-Deficit.md#the-four-dimensional-obstruction),
using cellular approximation **in this subcomplex**.
This proves the claim about distance 20.

The union of the radius-20 balls about the displayed vertices
has size at most
$$
            2\sum_{j=0}^5\binom{2n-1}j
                        \sum_{a=0}^{20}\binom na^2 .
$$
A uniform random ordering makes each candidate middle
set uniform by symmetry. The expected number of endpoints
in the union is at least one, proving the polynomial
density claim.

Consequently there is a matching cube and a fixed set $I$
of one or two of its axes for which
$$
               A=\{y:E(y^I,y)\le-2\},\qquad
               \Pr(A)\ge n^{-O(1)} .                         \tag{3}
$$
Here $y^I$ flips the axes of $I$. Indeed for one of the
two distances the density of ordered pairs satisfying
(2) among all ordered pairs at that distance is at least
$n^{-O(1)}$, by the number of neighbors. Use a random
ordered matching, a uniform transversal and the first
one or two axes. They give a uniform ordered pair at
the corresponding distance.

## Comparing to a distant copy after forgetting one error

Work on any $n$-cube with the binary labels and edge
bound above. Suppose $E\le3$ below distance $q$. Thus
$$
                       E\ge0\quad\text{above distance }n-q .     \tag{4}
$$
Suppose $q\ge8$. Splitting a shortest path into segments
of length below $q$, then using complementation, gives
$|E|=O(n/q)$ everywhere. Use
[uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
with weights $2s$. Reverse individual signs and retain
at most $2s$ labels on each axis, recording the full
readings of the remaining labels in $H$. Write $T(y)$ for
the set of retained labels in error at $y$, with each
label predicted by its owner's bit. For some integer
$K$ with $n/q\le K\ll n/q$ we have
$$
        |T(y)|\le K\quad\text{everywhere},\qquad
        |H|_{\rm length}\le K,\qquad \sum_i \sigma_i\le K,
$$
where $\sigma_i$ is the shortage below $2s$ on axis $i$.
For a pair $u,v$, write $J$ for its set of moving axes.
Then
$$
 E(u,v)= d_H(H(u),H(v))-\sum_{i\in J}\sigma_i
       +\sum_{a\in T(u)\triangle T(v)}
                         (1-2[\mathrm{owner}(a)\in J]).       \tag{5}
$$
In particular adding moving axes with the two words
held fixed can only decrease this expression.

Fix $I$ of size one or two and $A$ as in (3), without
yet requiring any density lower bound. For each set of
retained labels $S$ put
$$
 A_S=\{y\in A:S\subseteq T(y),\ |T(y)-S|\le1\}.
$$
We claim
$$
   \Pr(A_S)\le 8(n+1)(K+1)\,2^K
                        \exp(-(q-3)^2/(2n)).                  \tag{6}
$$
Partition by the word $H(y)$, the bits of $I$, and the
owner $j$ and bit $y_j$ of the omitted label $a(y)$,
using a separate value if no label was omitted.

Consider two members $y,y'$ of one part with
$d(y,y')>n-q+3$. If their error sets coincide, then
$$
               E((y')^I,y)\le E((y')^I,y')\le-2 ,
$$
by (5), since $y,y'$ agree on $I$. This contradicts
(4). Hence both labels $a(y),a(y')$ exist and are
distinct.

Put $z'=(y')^{I\cup\{j\}}$. If needed this moves the
omitted label's axis one step farther from $y'$,
so the edge bound gives
$$
                              E(z',y')\le-1.                   \tag{7}
$$
All axes of $I\cup\{j\}$ still move from $z'$ to $y$.
Changing the second word from that of $y'$ to that
of $y$ substitutes $a(y)$ for $a(y')$ on a **moving**
axis. The increase in (5), ignoring the nonpositive cost
of any further moving axes, is exactly
$$
             2\big([a(y)\in T(z')]-[a(y')\in T(z')]\big).
$$
Since $d(z',y)>n-q$, (4) and (7) imply $a(y)\in T(z')$.
The reversed conclusion also holds.

Order the names uniformly at random and retain a member
$y$ of this part if its own omitted label comes before
all other labels of $T(y^{I\cup\{j\}})$. Each survives
with probability at least $1/(K+1)$. The two conclusions
above prevent both members of any such distant pair from
surviving. In a part with no omission retain everyone.
The retained set has diameter at most $n-q+3$ and
therefore measure at most $\exp(-(q-3)^2/(2n))$ by
[bounded differences](Rare-Error-Entropy.md#classes-of-small-diameter).
Taking expectations and summing over the parts proves (6).

## A restricted noisy pair

Take a largest subclass $B\subseteq A$ with $|T(y)|$
constant, of measure $b\ge\Pr(A)/(K+1)$. We may suppose
$b>0$. Mark the short axes and all owners of the errors
at each corner. Use [restricted resampling](Restricted-Resampling.md#resampling-lemma)
in $B$ with a mask of inclusion probability
$\theta=1/(32K)$. In this trial both endpoints are
uniform on $B$, each independently of the mask. The
probability of hitting a mark at either is at most
$4K\theta$. The probability the mask has size at
least $q$ is at most $n\theta/q$. Hence with probability
at least $3/4$ both tests are avoided. Then (5) gives
$$
                  |T(y)\triangle T(y')|\le3,
$$
since all moving lists are full and have no errors
at the two ends. The sizes agree, so the difference
has size at most **two**. In particular $y,y'\in A_S$
for some common $S$, taking the intersection.

Let $u$ be the probability of sharing such a class
in the ordinary trial, starting uniformly on the whole
cube and resampling uniformly on the masked face. The
[change of measure](Restricted-Resampling.md#resampling-lemma)
with $\eta=1/4$ gives $u\ge b^2/8$. The ordinary trial
is independent bit noise at rate $p=\theta/2$. By
[the noise bound](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions),
$$
 \frac{b^2}8\le u\le\sum_S\Pr(A_S)^{1/(1-p)}
                \le (K+1)\big(\max_S\Pr(A_S)\big)^p ,
$$
since each vertex belongs to at most $K+1$ classes.
Together with (6) this yields
$$
       \frac{q^2}n\ll K\log\left(\frac{2n}{\Pr(A)}\right) .   \tag{8}
$$
For (3), we conclude $q^2/n\ll (n/q)\log(2n)$,
which is (1).
