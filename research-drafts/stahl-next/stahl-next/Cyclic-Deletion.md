# Alternation from a cyclic deletion identity

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The tensor proof](Ranked-Trees.md#an-order-theorem) ·
[Prescribed visits](Tree-Visits.md#moving-a-long-gap) ·
[Signed words](Tree-Word-Barrier.md#the-signed-density)

## A theorem for arbitrary signed weights

Let $l=2m-1\ge3$. Give the ordered $l$-tuples of distinct
elements of a finite set signed weights $\mu$, invariant
under cyclic rotation. For every fixed list of $l-1$
distinct entries suppose
$$
 \sum_{i=1}^{l-1}(-1)^{i-1}
    \sum_z\mu(y_0,\ldots,y_{i-1},z,y_i,\ldots,y_{l-2})=0,       \tag{1}
$$
where $z$ ranges over unused elements. Insertion at $i=l-1$
appends the element.

Fix **any** total order on the set. Rotate each tuple to
put the median first. The total weight for which the rest
of the tuple alternates below, above, below, above and so
on is
$$
                        \binom{2m-2}{m-1}^{-1}
                         \sum_x\mu(x).                          \tag{2}
$$
No positivity or graph is required. In particular the
[rank theorem on spanning trees](Ranked-Trees.md#an-order-theorem)
follows just from its one-visit deletion relations.

The useful precedent is the [cyclic simplex argument of
OpenAI](https://github.com/openai/math/blob/main/preprints/The-l1-Bass-Conjecture-for-Discrete-Groups-October-5-2026/build/sections/03-cyclic.tex#L26-L65).
There idempotence of the matrix in the group algebra means
summing over insertions in *each* gap gives the same
shortened weight. This implies alternating cancellation
when the gap count is even. Here we use only (1), which
also works when the individual gap sums disagree.

## The two arcs at a rank swap

Interchange two consecutive ranks $a<b$. Only tuples
containing both can change their status. By rotation it is
enough to count those with $a$ at position zero, and multiply
the difference by $l$. Write $L,H$ for entries below both
or above both. Let $B$ be the string of these letters
strictly between $a$ and $b$ in the traversal, and $C$ the
string after $b$ up to $a$. One has odd length, the other
even. Set
$$
  U(D)=[D=(LH)^j\text{ for some }j\ge0],\qquad
  V(D)=[D\text{ has odd length and alternates}].
$$
The event indicator before the swap minus that afterwards is
$$
                         V(B)U(C)-U(B)V(C).                     \tag{3}
$$

Indeed if neither $a$ nor $b$ is median nothing changes.
If $b$ is at even position, before the swap one can start
at $a$ as median with $b$ above, or at $b$ as median with
$a$ below. In both cases $C$ must be a string of $LH$
pairs. In the first case $B$ starts and ends low, in the
second high. These are exactly the two ways $V(B)=1$.
After the swap neither can work in this parity. At odd
position of $b$ interchange $a,b$, reversing the sign
and swapping the strings. This proves (3).

For any odd string $D$,
$$
                V(D)=\sum_{i=1}^{|D|}(-1)^{i-1}U(D-i),          \tag{4}
$$
with letters numbered from one. Indeed insert a letter
into a string of $LH$ pairs. Every insertion making two
identical neighbors permits either deletion with opposite
signs. The only remaining insertions put $H$ first or $L$
last, with positive signs. This includes the empty starting
string.

Sum (1) over shortened tuples starting at $a$, containing
$b$, with both intervening strings made of $LH$ pairs.
By (4) insertions into the first string give $V(B)U(C)$,
and insertions into the second give $-U(B)V(C)$ because
of the intervening $b$. Thus (3) sums to zero. The total
event weight is independent of order. Averaging the order
uniformly gives (2), since exactly one of the equally likely
sets of $m-1$ positions below the median works.

## Recovering the tree count

Use complementary pairs as the elements, weighting each
tuple by the normalized signed weights of all tree paths
with that ordered tuple. A path visits distinct pairs by
[the forest property](Tree-Errors.md#the-law), and cyclic
rotation preserves weight. To see (1), first choose actual
vertices representing the shortened tuple, closing at
the complement of the first. Sum over the missing vertex.
By the [gap forms](Tree-Visits.md#the-gap-forms) the only
possible contribution has distance one in every gap,
including the gap with the missing visit. All other
choices give zero. When all distances are one, the
[long-gap relation](Tree-Visits.md#moving-a-long-gap)
is exactly (1), since one gap has length two and all
the others length one. Sum over the representative choices.
This proves the rank theorem.

In particular the proof works for any cyclic reweighting
that still obeys (1). A reweighting by the product of
arbitrary vertex weights generally loses it, since the
inserted vertex is now tested in every gap.

## A limitation even with two ordered tiers

Suppose an antipodal signing is multiplied by the sign of
membership of one point. The result is a sign on complementary
pairs. A constant word on the projected geodesic would prove
the desired one-change result. One might hope to obtain it by
putting the two signs in successive tiers and varying all
the orders within those tiers.

In fact there are cyclic weights on **distinct tagged signs**
which satisfy (1), hence the rank identity for every order,
whose projection to the $m$ even sites in signs is **any**
prescribed ordinary cyclic probability law $P$ on $m$ signs.
For example $P$ may be uniform on rotations of a nonconstant
word. In this example the signed mass of *each* constant
projected word is zero.

Use the [signed density](Tree-Word-Barrier.md#the-signed-density)
with ordinary cyclic words in place of antiperiodic words.
Thus define the length-$l$ cyclic sign sequence $h$ by
$h_{2j\bmod l}=s_j$ without negations, and use (1) of that
proof for $s$. The proof by products of signs still gives
projection $P$, since it uses only stationarity inside $P$.
The [Stokes moment relations](Tree-Word-Barrier.md#the-stokes-relations)
still hold. With three or more odd gaps the moments vanish,
and with just one they are independent of which gap is odd
by ordinary rotation, without the factors $(-1)^b$.

In particular, for any $l-1$ specified sign tests the
alternating sum over insertion of one untested visit is
zero. To see this expand the tests in monomials. For a
nonempty monomial, fix a tested visit as origin on the
shortened circle, changing the overall sign of the sum
at most, since the number of slots is even.
Group the insertion slots by the gaps between tested visits.
An even gap gives cancellation in pairs. The odd gaps have
alternating coefficients and are even in number. If there
are at least four, lengthening one still leaves at least
three odd gaps so every moment vanishes. If there are two,
the two terms have the same moment and cancel. The empty
monomial gives zero directly.

Now independently tag the $l$ signs with a uniform permutation
of $1,\ldots,l$. For a shortened tuple with distinct tags the
missing tag is prescribed and every insertion has the same
tag factor $1/l!$. Thus (1) holds by testing the shortened
signs. For repeated tags all terms are zero. This proves
the assertion, including for orders that mix the tiers.

The missing constraint is geometric. In the Johnson graph
the two neighbors of an unobserved visit restrict its possible
replacements. With tags, the same missing tag is available
at every position. Any stronger use of (2) must preserve some
such dependence on the actual sites.

## Replay

Run [the integer check](cyclic_deletion.py) with
`python3 -B cyclic_deletion.py`. It checks the indicator
difference against the full deletion sum at each rank swap,
then constructs the tagged-sign law before assigning tags
for every orbit of binary words through $m=7$. Each orbit
gives one extreme cyclic probability law. At $m=7$ there
are 24,576 swap tests and 81,920 insertion tests on the
20 orbits, in addition to all the projection checks.
