# Block refreshment and coding on almost clean cubes

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Common concentration measure](Palette-Expansion.md) · [Predictable exchanges](Predictable-Paths.md) · [Comparison errors](Concentrated-Owners.md)

## A reduction to conditional coding

Take a matching cube of dimension $n$ with sign palette $f$ of
length $2sn+\Delta$, $\Delta\ge0$, antipodal on this cube and
with Hamming distance at most $2s+1$ on every exchange of the
middle Johnson layer, $s$ a nonnegative integer. Use disjoint
lists of $2s$ designations for each direction, signed point
comparisons $g$ on those lists and zero off them. As in
[the waist estimate](Palette-Waist.md#the-estimate), set
$$
 Z=(f-g)/2,\qquad Q=\mathbb E\sum_i e_i,\qquad
 a_i(x)=e_i(x)+e_i(x^i),\qquad J=\mathbb E\sum_i a_i^2 .
$$
Here $e_i$ counts errors against $g$ among the designations of
direction $i$. Put
$$
 T=\log(2+\min(n,s))\big(1+(nJ)^{1/4}+\sqrt J\big).
$$

Partition the input coordinates into $k$ blocks $B$. Each block
selects a subset $I_B\subseteq B$ **using only the bits outside
$B$**. On fixing these outside bits and the bits of $I_B$,
encode $Z$ by any finite message, with a decoder knowing these
fixed bits. All expectations for an individual block use a
uniform cube point. Write

* $H$ for the sum over blocks of the conditional entropies of the
  messages in nats, given the fixed bits,
* $D$ for the sum over blocks of the mean errors in sum norm of
  the decoded vectors, and
* $m=\sum_B\mathbb E |I_B|$.

If $C T\log(2n)\le r\le\sqrt n$ for a sufficiently large
absolute constant $C$, then **at least one** of the following
inequalities holds:
$$
 \boxed{\qquad
       \Delta<4r,\qquad
       k+\sqrt{km}+\sqrt{sQ}+D\ \gtrsim\ r^2/\sqrt n,\qquad
       1+H\ \gtrsim\ r^2/(\sqrt n\,T).
       \qquad}                                                   \tag{1}
$$
In particular the selected bits themselves cost no entropy in
this test, even if their positions vary with the outside bits.
The subsets and the codes can use different exterior information
in every block. No compatibility between the codes is required.

## One pass through the blocks

Start at a uniform $X$ and pass through the blocks in a fixed
order, updating only the bits of the current block. For a current
point $U$ first resample the selected bits by fair independent
coins to get $V$. Send the message for $Z(V)$. Now resample the
remaining bits of the block uniformly given the selected and
outside bits and the message just sent, getting $U'$. All these
points separately have the uniform law by induction, and
$$
         \sum_B\mathbb E\|Z(U')-Z(V)\|_1\le 2D.                 \tag{2}
$$
Indeed both readings can use the same decoded value and both
have the original conditional law given the fixed bits and
message. Let $Y$ be the final point.

The mutual information obeys
$$
                             I(X;Y)\le H.                        \tag{3}
$$
For the conditional entropy of the new block of $Y$ given $X$
and preceding blocks of $Y$, the current $U$ is then fixed.
The selected bits contribute $|I_B|\log 2$. The others
contribute the log size of the message class averaged over
the resampling. On averaging over $U$ too, the sum is
$|B|\log 2$ minus the block's conditional message entropy,
since $V$ is uniform. Sum by the chain rule.

Write $L_B$ for the selected coordinates actually flipped on
going from $U$ to $V$. Let $c_B$ be the least number of changes
of the parity of the palette along a shortest Johnson path from
$U$ to $V$. Since the original palette distance on one step is
at most $2s$ plus this parity change,
$$
      D_f(U,V)\le 2s|L_B|+c_B,\qquad
             \mathbb E\sum_B c_B\le 2k+\pi\sqrt{km}.            \tag{4}
$$
To see the expectation bound, condition on the bits outside
$B$, the nonselected bits in $B$ and the flip coins producing
$L_B$. The starting bits on $L_B$ are still uniform and all of
them are reversed. Apply the [matching path estimate](Predictable-Paths.md#the-adaptive-path-theorem)
and use Cauchy–Schwarz over the blocks.

For every realization,
$$
 \begin{aligned}
    \langle f(X),Z(U)-Z(V)\rangle
       &\le D_f(U,V)-2s|L_B|+2\sum_{i\in L_B}e_i(X)\\
       &\le c_B+2\sum_{i\in L_B}e_i(X).
 \end{aligned}                                                   \tag{5}
$$
The key point is that $g$ on the current block still agrees
with its initial value, however the earlier blocks were
resampled. Thus the scalar product with the change of $g/2$
is exactly $2s|L_B|-2\sum_{i\in L_B}e_i(X)$.

Given $X$, the sums $\sum_{i\in I_B}(2[i\in L_B]-1)e_i(X)$
are successive martingale differences with total second
moment at most $\sum_i e_i(X)^2$. Each block's selection is
known before drawing its flip coins. Since $e_i\le 2s$ and
$\langle f(X),Z(X)\rangle=\Delta/2+\sum_i e_i(X)$, telescoping
(5) with (2) gives
$$
        \mathbb E\big(\Delta/2-\langle f(X),Z(Y)\rangle\big)_+
                     \ll k+\sqrt{km}+\sqrt{sQ}+D .              \tag{6}
$$
This uses only the sum of the initial errors, even when a
selected set depends on all preceding draws.

## Testing the information bound

Assume $\Delta\ge4r$. Use [the common measure](Palette-Expansion.md#expansion-away-from-antipodes)
on corrected values and lift it to the law of $Y$ by weighting
only according to $Z(Y)$. Its density relative to the uniform
law is bounded by $K=C'\sqrt n/r$. Reweight the joint law in
the same way. Unless the middle inequality of (1) holds with
a suitable constant, (6) and Markov give
$$
            \Pr\{\langle f(X),Z(Y)\rangle\ge r\}\ge1/2
$$
in this reweighted law. In contrast, with the same marginals
taken independently its probability is at most $\exp(-cr/T)$
by the simultaneous bound for odd Lipschitz tests, fixing $X$.
Consequently the new mutual information is at least
$cr/(2T)-\log 2$ by the binary relative entropy inequality.

It is at most $KH$. Indeed the new conditional law of $X$
given $Y$ is unchanged. Average its relative entropy from the
**original** marginal of $X$, costing at most $K I(X;Y)$.
Replacing the reference by the new marginal can only decrease
the average. This proves the final alternative of (1).

## Selecting the unclean directions before coding

One can choose a partition into blocks of sizes differing by
at most one and selections as above so that, for $1\le k\le n$,
$$
      m\le4Q,\qquad
      \sum_B\mathbb E\sum_{i\in B\setminus I_B} a_i
                                 \ll (\sqrt n+Q)/\sqrt k .      \tag{7}
$$
In particular the remaining total mean sum length of unclean
steps in all the coding problems is at most a constant times
the last bound. Here unclean means $a_i>0$ and the sum length
is at most $1+2a_i$. Each square of four clean steps traces stays
and immediate reversals by [the clean square argument](Palette-Waist.md#clean-squares-and-a-planar-form).

For the proof, for every $i$ consider the absolute edge
differences of $e_i$ in directions $j\ne i$. Put each on just
one endpoint of the edge, obtaining an array $b_{ij}(x)$.
These endpoints can be chosen so that
$$
          \mathbb E\sum_i \left(\sum_{j\ne i} b_{ij}^2\right)^{1/2}
                                     \ll \sqrt n+Q .           \tag{8}
$$
Indeed on steps with some missing change among the moving
designations, count all nonmoving changes individually, at
expected total cost at most $4Q$ as in
[square fitting](Square-Fitting.md#a-pointwise-square-root-bound).
On other steps there can be just one nonmoving change, which
then is exactly the prescribed unpaid label. Use
[the frequent-label charges](Frequent-Corners.md#keeping-a-small-support-at-the-charged-endpoint)
with threshold zero. Merging the label counts by owner pair
can only decrease their sum of square roots. The two retained
labels cost at most $\sqrt{2n}$ and the remainder has expected
cost $O(1+\sqrt Q)$ by that result. This proves (8).

For each block $B$ and $i\in B$ let $q_i$ be the conditional
mean of $a_i$ given the exterior of $B$. Then
$$
    \mathbb E|a_i-q_i|\ll
       \mathbb E\left(\sum_{j\in B\setminus\{i\}} b_{ij}^2\right)^{1/2}.
                                                                    \tag{9}
$$
In fact $a_i$ is independent of bit $i$. Use the first-moment
cube Poincaré bound on $B\setminus\{i\}$ separately for
$e_i(x)$ and $e_i(x^i)$, with the endpoint choices translated
by the $i$-flip in the second application. The bound with one
charged endpoint follows directly from
[the first moment estimate on forms](Cube-Winding.md#a-cube-estimate-for-forms):
if $D_j=(I-\operatorname{flip}_j)/2$ and $A_j$ equals
$D_j e_i$ at the chosen endpoint and zero at the other,
$D_j e_i=2D_j A_j$. Thus the centered function on that cube
is $2(\sum_jD_j)^{-1}\sum_j D_j A_j$.

Choose $I_B$ to consist of those $i\in B$ with $q_i\ge1/2$.
Summing the means gives $m\le4Q$. For every excluded $i$ the
integer $a_i$ is at most $2|a_i-q_i|$. Use a uniformly random
partition with prescribed almost equal sizes. Given $i$, any
other direction belongs to its block with probability at most
$2/k$. Applying Jensen in (9) and then (8) proves (7) on
average and hence for some partition.

## The target coding estimate

For example suppose $s$ is bounded, $Q=O(\sqrt n)$, and take
$k=\lceil n^{1/100}\rceil$, $r=n^{1/2-1/1000}$. Then
$T\ll n^{3/8}$. Use (7), and put
$$
        d_B=|B\setminus I_B|,\qquad
        M_B=\mathbb E\left[\sum_{i\in B\setminus I_B} a_i
                             \ \middle|\ \text{fixed bits}\right].
$$
It would suffice in each conditional problem to code $Z$ at
mean sum error
$$
     O\big(M_B+\delta\big),\qquad
     \delta=n^{1/2-14/1000},
$$
with conditional entropy $O(n^{1/12})$. Indeed (7) would
give $D\ll n^{1/2-4/1000}$, and both the second and third
alternatives of (1) would fail for large $n$. This would
force $\Delta<4r$. The point of (7) is that the cost linear
in the unclean steps is affordable **after** selection.

### The case of a clean cube

Here is the conditional coding bound for $M_B=0$. More generally
let $Z$ be a map from a $d$-cube, taking steps of length at
most one, with all squares tracing stays and immediate reversals.
For $0<\epsilon<1/4$ and $\delta>0$ with
$\epsilon\delta\ge C\log(2/\epsilon)$ there is a code with
$$
    \text{entropy}\ \ll 1+\frac{d\log^2(2/\epsilon)}
                                       {\epsilon^2\delta^2},
     \qquad
    \Pr\{\text{error}>\delta\}\le\epsilon .                       \tag{10}
$$
The error here uses the original metric. To convert to a
mean bound, the failure message can decode to any chosen
value, for instance one minimizing mean distance to the image.
For the palettes above choose $\epsilon=n^{-1/50}$ and a value
with second moment of distance $O(d)$, as shown below. This
gives mean error $O(\delta)$ and entropy $O(n^{1/12})$.

Indeed lift the map to the tree of reduced walks in its image
graph, giving each nonconstant edge unit length. From a fixed
starting point append each traversed edge to the walk and cancel
immediate reversals. The result depends only on the endpoint:
cube walks to that endpoint are related by cancellations and
swapping consecutive distinct directions, and each square has
trivial reduced walk. The lift is $1$-Lipschitz for cube distance
and its tree distances dominate original distances. Restrict to
the finite subtree spanned by the image.

Use a tree median, so each component off that vertex has at
most half the mass. Such a vertex exists by walking toward a
component of mass greater than half while possible. For any
component the distance to its complement is $1$-Lipschitz on
the cube and vanishes on at least half its points. Its second
moment is at most twice its variance. The sum of all those
variances is $O(d)$ by cube Poincaré since each edge affects
at most two components. Thus the second moment of the tree
distance to the median is $O(d)$. A pair of independent
points has mean squared distance $O(d)$ by the triangle
inequality, giving the stated choice of decoder value.

Now cut the tree at distances from the root in one uniformly
shifted lattice of spacing $\delta/2$, discarding a strip of
width $t=\epsilon\delta/20$ on each side of every cut. Some
shift discards at most $\epsilon/2$ of the mass. Each remaining
component has diameter at most $\delta$ and distinct components
are separated by at least $2t$.

Only $\exp(O(1+d\log^2(2/\epsilon)/t^2))$ such components
are needed to cover all but a further $\epsilon/2$ of the
mass. For detail, let $p_j$ be the cube mass of the closed
$j$-neighborhood of a component's preimage. By the
[small-set bound](Concentrated-Owners.md#small-sets-in-the-matched-cubes)
for $j\ge1$,
$$
             p_j\sqrt{\log(e/p_j)}
                  \le p_j+C_0\sqrt d\,(p_{j+1}-p_{j-1}).
$$
All vertices incident to the boundary are in the indicated
annulus. Let $u=\lfloor t/2\rfloor$. If
$p_u<\exp(-C_1(1+d\log^2(2/\epsilon)/t^2))$ with $C_1$
large enough, this implies
$p_{j+1}\ge(1+10\log(2/\epsilon)/t)p_{j-1}$ for $1\le j<u$.
Iterating gives $p_u\ge(2/\epsilon)p_0$ since
$t\ge C_2\log(2/\epsilon)$ with $C_2$ large. The
$u$-neighborhoods are disjoint. Thus the small ones together
start with mass at most $\epsilon/2$, and the others have the
stated cardinality bound. Send the component name for those
others, with one extra message for failure. This proves (10).

The remaining issue for (1) is coding with nonzero $M_B$.
The clean lifting argument uses every square and by itself
does not bound the cost of repairing even a sparse set of
unclean steps.
