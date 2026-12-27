# One assignment of actual points on the entire middle layer

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Uniform errors on a cube](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem) ·
[The middle-layer projection](Concentrated-Owners.md#a-preliminary-bound-on-the-sum-of-errors)

## The stability theorem

Give the $2n$ points nonnegative real weights $w_i$,
$n\ge2$. Let $f$ be a list of $N$ binary signs on the
$n$-sets of these points, opposite at complements. Suppose
$$
  \left|d_H(f(X),f(Y))-\sum_{i\in X\triangle Y}w_i\right|
                                 \le C \qquad\text{for all }X,Y.
                                                                    \tag{1}
$$
One can assign **one actual point per label** and orient the
labels individually so that the following hold, with absolute
constants.

* Writing $w'_i$ for the numbers of assignments,
  $\sum_i|w'_i-w_i|=O(C)$.
* At **every** middle set $X$ at most $O(C)$ labels differ
  from the membership sign of their assigned point.

The assignments are simultaneous over all middle sets and
all matchings. Neither the number of points nor the weights
affect the constants. In particular on $KG(2n,n-1)$ in the
[marked setting](Opposite-Slices.md#two-distances) for a
saving with first three-unit distance $r$, take the original
point weights and $C=O(n/r)$, by subdividing paths into
pieces shorter than $r$ and using complementation. Restoring
the added stars preserves the same error sets.

## One assignment in mean

Put $W=\sum w_i$. Complementary sets give $|N-W|\le C$.
For uniform pairs at distance $t=\lfloor n/4\rfloor$ the
mean baseline is $Wt/n$. The
[Johnson spectral estimate](Concentrated-Owners.md#a-preliminary-bound-on-the-sum-of-errors)
gives a lower bound on the mean output distance of
$$
            Nt/n+c_0\sum_a(1-W_1(f_a))
$$
for all large $n$ and an absolute $c_0>0$, where $W_1$
is squared projection onto the linear span of point signs.
Here oddness at complements excludes every even level.
Thus $\sum_a(1-W_1(f_a))=O(C)$. Use the signed point
approximation proved there. Assign each name to its closest
signed point, with any fixed choices in ties. Write $T(X)$
for the erroneous labels. We have $\mathbb E|T(X)|=O(C)$.

For the finitely many smaller $n$ use distance one. The
disagreement multiplier $j(2n+1-j)/(2n^2)$ at level $j$
is strictly larger for $j>1$ than at level one, where it
is $1/n$. This gives the same conclusion by finiteness
once every linear sign is a signed point. Indeed the
coefficients in a sum of point signs have pairwise
differences in $\{0,\pm1\}$ by exchanges. Up to adding a
common constant they are zeros and ones. If both occur at
least twice, the sum takes at least three different values
on the middle layer. This proves the assertion.

## Matching through a prescribed vertex

Fix **any** $X$. Match its points uniformly to those outside
$X$, obtaining a matching $M$. On the transversal cube of
$M$, the global assignment restricts to signed coordinate
predictions. Also (1) holds with input weight $w_i+w_j$
on a matched pair $ij$. Hence the
[cube theorem](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
gives a second assignment, which may depend on $M$, with
at most $O(C)$ errors everywhere on this cube.

Let $D(M)$ count the labels whose two predictions are
different **as functions** on this cube. Each of these
disagrees on at least half the transversals. We will show
$$
                        \mathbb E_{M\mid X}D(M)=O(C).           \tag{2}
$$
For a uniform transversal $Y$ restrict attention to the
event $B$ that $|d(X,Y)-n/2|\le2\sqrt n$, using Johnson
distance. Its complement has probability at most $1/16$
for every $M$, by the binomial variance. Counting only
disagreements on $B$ gives
$$
        (1/2-1/16)D(M)
                  \le \mathbb E_{Y\mid M}[\mathbf1_B |T(Y)|]
                            +O(C).
$$

After averaging over $M$ through $X$, the distribution
of $Y$ conditional on any given distance $j$ is uniform
on that sphere by symmetry. Its density relative to the
uniform middle layer at this sphere is
$$
    \frac{2^{-n}\binom nj}{\binom nj^2/\binom{2n}n}
                 =\frac{\binom{2n}n}{2^n\binom nj}.
$$
On $B$ this is bounded by an absolute constant by Stirling's
estimates. Thus (2) follows from the mean error bound.
Keeping the whole binomial distribution without the central
restriction would give an unbounded density ratio.

In particular $|T(X)|\le D(M)+O(C)$ for every $M$ through
$X$, proving the pointwise assertion after averaging.

## The assignment counts

For $a_i=w'_i-w_i$, the cube theorem also gives
$$
            \sum_{ij\in M}|a_i+a_j|\le 2 D(M)+O(C),
$$
because changing one signed coordinate assignment alters
two counts at most. Averaging (2) also over a uniform $X$
makes $M$ uniform on all perfect matchings. For three
uniform distinct points $i,j,k$ the identity
$2a_i=(a_i+a_j)+(a_i+a_k)-(a_j+a_k)$ gives
$2\mathbb E|a_i|\le3\mathbb E|a_i+a_j|$.
Consequently
$$
              \sum_i|a_i|\le3\,\mathbb E_M\sum_{ij\in M}
                                             |a_i+a_j|=O(C),
$$
as required.

## The stars have the positive orientation at the sites

Now suppose the $N=W+3$ labels in (1) are the middle
palettes of a monotone complementary extension of an actual
cover at demand $1+w(S)$ on the $(n-1)$-sets of $2n$
points. Here $w(S)=\sum_{i\in S}w_i$. Let $P(S)$ denote
even just the original colors at each such site. In particular
$$
 |P(S)|\ge1+w(S),\qquad P(S)\subseteq P(S+i)\quad(i\notin S).
$$
Use the preceding assignments, writing $A(S)$ for the set
of names whose assigned point belongs to $S$, **always
using positive membership**. Then
$$
             |P(S)\triangle A(S)|=O(C)
                   \qquad (|S|=n-1\ \text{or}\ n).             \tag{2a}
$$
In particular for the actual marked price there is one
assignment approximating every demanded palette and every
middle palette within $O(n/r)$, uniformly in the weights.
This refines the [general site estimate](Fold-Cutoff.md#from-mean-error-to-error-at-every-site)
in this regime. It does not assume a choice maximizing
the number of full stars.

To see this, before changing any orientations let $b_i$
count the labels with negative orientation assigned to $i$.
Take a uniform site $S$. With an expected $O(C)$ exceptions,
all labels in $P(S)$ are positive with owner in $S$.
Indeed positive labels owned outside $S$ and negative labels
owned inside $S$ are errors at at least $n$ of its $n+1$
extensions. These exceptions number $O(C)$ even at a
fixed site. A negative label owned at $j\notin S$ and in
$P(S)$ must be an error at $S+j$. The expected number
of these is bounded by
$$
       \sum_{\text{negative labels }a}
          \Pr(j\notin S)\Pr(a\in T(X)\mid j\in X)
                 \le 2\mathbb E |T(X)|=O(C),
$$
where $j$ in each term is the owner of $a$ and $X$ is
a uniform middle set.

It follows that
$$
  1+\frac{n-1}{2n} W\le\mathbb E|P(S)|
      \le\frac{n-1}{2n}\left(W+3-\sum_i b_i\right)+O(C).
$$
Since $C\ge3$ by complementation, $\sum_i b_i=O(C)$.
Changing all orientations to positive therefore costs
$O(C)$ even pointwise at the middle sets. At any site
$S$, each member of $P(S)-A(S)$ is now an error at $n$
extensions, giving $|P(S)-A(S)|=O(C)$. Finally
$|A(S)|\le w(S)+O(C)$ and the demand gives the reverse
difference bound. This proves (2a).

There is a stronger local constraint on losses. For each
middle set $X$ and each $i\in X$ write $T_i^-(X)$ for
the labels assigned to $i$ absent at $X$. At every site
$S$, all the sets
$$
           T_i^-(S+j)\qquad(i\in S,\ j\notin S)
$$
are contained in **the same** list $A(S)-P(S)$ of size
$O(C)$. Thus even their union has this bound. By
complementation this also controls the union of the
surplus labels on owners outside a fixed $(n+1)$-set
over all its middle subsets.
