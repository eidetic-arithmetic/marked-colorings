# Symplectic rank forced by an odd interlacing count

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result in every rank

Let $\mathcal M$ be a family of $k$-sets on a finite ordered
ground, $k\ge2$. Write $P$ for the incidence matrix of their
$(k-1)$-faces, with the members as columns. Work over
$\mathbb F_2$. A cycle of members means an element of $\ker P$.

Let $R$ be a symmetric matrix indexed by $\mathcal M$, supported
on disjoint pairs and satisfying
$$
                             PRP^{\mathsf T}=0.                    \tag{1}
$$
An interlacing pair alternates between the two sets in the order
on their union. Assume that an odd number of unordered pairs
with $R_{C,D}=1$ interlace.

**Then $\operatorname{rank}R\ge2k$ and $\dim\ker P\ge k$.**
Moreover, partition the columns into blocks whose spans form
a direct sum. Some diagonal block alone satisfies the odd
interlacing hypothesis and both inequalities. One may use the
components under sharing a $(k-1)$-face, or the finer components
obtained by joining members in a common minimal nonzero cycle.

In the [cone-point setting](Cone-Squares.md#the-bounds) on
twelve points, a coloring with fewer than 90 misses therefore
requires **five independent cycles in a single component of
inactive misses**. This proves 90, for example, if no four-set
extends to more than two inactive misses. In that case each
shared face imposes equality of the two coefficients of a cycle,
giving dimension at most one per component. These conclusions
assume every six-set has a colored site, every active miss has
a private face, and for each inactive miss there is a point in
all misses disjoint from it.

## A signed cycle with odd count

A signed face is a pair of disjoint sets, representing its
positive and negative points. Let $\tau$ reverse signs and
$u_j$ be the indicator of alternating from positive on $j$
points. If $\delta$ sums over one-point deletions, then the
[word identity](rainbow-pairs.md#signed-faces-and-alternating-words)
gives
$$
                      \delta u_{j-1}=(1+\tau)u_j,\qquad j\ge2.  \tag{2}
$$

Orient the edges of $R$ arbitrarily and let $W$ be the
directed matrix. Thus $W+W^{\mathsf T}=R$. Take the chain $Z$
on signed faces of size $2k-1$ which at $(C,B)$, of sizes
$k,k-1$, has coefficient $(WP^{\mathsf T})_{C,B}$, and add
the reversed faces with the same coefficients. This chain is
a cycle. Deleting twice on the smaller side cancels by the
ordinary boundary identity. The boundary on equal sides is
$P(W+W^{\mathsf T})P^{\mathsf T}=0$.

The sum of $u_{2k-1}$ on $Z$ is odd. Reversed faces cannot
contribute since they have fewer positive points than negative.
For a directed pair $C,D$, a contributing deletion on
$(C,D)$ must delete from $D$, and (2) gives the interlacing
indicator. This also proves that **if an orientation satisfies
$PWP^{\mathsf T}=0$, the interlacing count is even**.
In fact the unreversed half is then a cycle itself, so
summing (2) on it gives zero, and again the negative-start
indicator vanishes.

For a partition as in the statement, the matrix spaces
$L_i\otimes L_j$ for the column spans $L_i,L_j$ form a direct
sum over ordered pairs of blocks. Thus (1) holds separately
on every rectangular block. Between two different blocks
orient all edges from the first to the second and use the
preceding evenness observation. One diagonal block must
retain odd parity. For the assertion on minimal cycles, every
dependence splits as a sum of minimal ones by removing a
minimal dependent subset of its support and repeating. Thus
the chosen blocks have independent spans as required.

## The number of signed labels needed

Put $m=2k-1$. Consider the signed complex of all subfaces of
faces in the support of $Z$. Suppose its nonempty faces receive
labels from $\{\pm1,\ldots,\pm d\}$, oppositely under reversal,
and comparable faces never have opposite labels.
**Then $d\ge m$.**

Here are details to avoid any dimension assumption on an ambient
complex. On a face of size $j$, let $h_j$ count modulo two
the full flags of nonempty subfaces whose $j$ labels have
different absolute values and alternate from positive in order
of increasing absolute value. Then
$$
                 \delta h_{j-1}=(1+\tau)h_j \qquad (j\ge2).
$$
Indeed send a full flag to its simplex on the signed labels,
sending a repeated label to a degenerate simplex of value
zero. This operation commutes with boundary because the two
deletions at a sole repeated pair cancel, and with more
repetitions every deletion is degenerate. Summed over flags,
the interior deletions pair off by the two ways of filling a
missing rank. The final deletions are precisely the flags
on the one-point subfaces of codimension one. Apply (2)
on the signed labels.

Consequently $v_j=h_j+u_j$ has the form
$\delta w_{j-1}+(1+\tau)w_j$ with $w_0=0$. Indeed $v_1$
is invariant and every invariant function on nonempty faces
is a sum $(1+\tau)w$ by choosing one of each opposite pair.
Inductively $v_j+\delta w_{j-1}$ is invariant by the two
recurrences and $\delta^2=0$. Summing on the invariant
cycle $Z$ now shows $h_m$ has odd sum, requiring $m$
different absolute values.

## The symplectic labels

On $E=\mathbb F_2^{\mathcal M}/\ker R$ use the form induced
by $R$. It is nondegenerate and alternating, so its dimension
is $2s$ and every totally isotropic subspace has dimension
at most $s$. Write $e_C$ for the image of the coordinate
vector at $C$. For each ground point $x$ take
$$
                   E_x=\operatorname{span}\{e_C:x\in C\}.
$$
This subspace is totally isotropic since two members through
$x$ cannot be disjoint.

For a set $A$ put $E(A)=\bigcap_{x\in A}E_x$, with
$E(\varnothing)=E$. On each nonempty signed face $(A,B)$
in the complex, $E(A),E(B)$ pair nontrivially. Indeed the
face is under an ordered edge $C,D$ of $R$, in one of the
two orientations, so the spaces contain the respective
vectors $e_C,e_D$ pairing to one. They are therefore nonzero
and distinct, since at least one is totally isotropic.

Give a space of this kind weight its dimension if isotropic,
and weight $s+1$ for $E$. Use absolute label
$$
                 \mathrm{wt}(E(A))+\mathrm{wt}(E(B))-1
$$
and give it sign according to a fixed total order comparing
the two spaces. The range of absolute values is $1$ to $2s$
since the sides are not both empty. Reversal switches sign.
On enlarging a face both spaces shrink weakly by inclusion.
A strict decrease of either strictly decreases the absolute
label, and if neither changes the sign stays fixed.
The label bound gives $2s\ge2k-1$, hence $s\ge k$.

Finally the image of the row space of $P$ in $E$ is totally
isotropic by (1), of dimension at most $s$. It has codimension
at most $\dim\ker P$, since this is the codimension of the row
space before taking the quotient. Thus $\dim\ker P\ge s\ge k$.
Apply the same proof on the diagonal block identified above.
