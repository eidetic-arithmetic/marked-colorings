# One matching retaining two largest polar ranks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The simultaneous selection theorem

Partition a finite ground set into blocks of arbitrary sizes. A
matching uses pairs within blocks. Its profile counts the pairs
in each block. For a point $a$ write $e_a$ for its unit vector
over $\mathbb F_2$ and identify $ab$ with $e_a+e_b$.

Let $F,G$ be alternating multilinear forms of orders $f,g$ on
the point space. Their orders can differ. They can also be
defined on just the subspace spanned by the allowed pairs. Say
$F$ supports a profile $p$ of size $f$ if some matching of that
profile has nonzero evaluation under $F$. The order of its
arguments does not matter over $\mathbb F_2$. Allow constant
forms of order zero.

**If $F$ supports $p$ and $G$ supports $q$, some matching
contains submatchings witnessing both. In each block the smaller
submatching can be taken inside the larger.** Thus for equal
profiles the *same* matching has both evaluations one.

Fix $F,p$ and a block with $p_i>0$. Call a pair bad if no
witness for $F,p$ contains it. Interchanging the ends of a bad
pair preserves the evaluation on **every** matching of profile
$p$. Indeed if only one of $a,b$ is used, the sum of the old
and new evaluations is the evaluation with the moving pair
replaced by $ab$. If they lie in different pairs use
$$
 F(ac,bd,\ldots)+F(bc,ad,\ldots)=F(ab,cd,\ldots),                \tag{1}
$$
by multilinearity and alternation, with the same other pairs
on all three terms. If both are unused or paired together
there is no change.

It follows that badness, with equality included, is an
equivalence relation in this block. In fact the transposition
of $a,b$ preserves the whole bad-pair set, so $bc$ bad implies
$ac$ bad. There are at least two classes since a witness uses
this block. The analogous facts hold for $G,q$.

While some block is still required by both forms, pick there
a pair crossing both partitions. Such a pair exists. Take two
points in different classes of the first partition. If they
lie in the same class of the second, any point outside that
class works with at least one of them. Contract both forms
by the chosen pair, delete its two points, and decrease both
profile entries by one. Each contracted form separately has a
witness, by the choice of pair. Induction applies. Once no
block is required by both, the remaining witnesses are on
disjoint blocks and we may take both. This proves the theorem.

The corresponding statement for three forms fails even for
one pair on three points. The three coordinate functionals
each need their own point to occur.

## An application to alternating matrices

Given an alternating bilinear form $V$ on points, take its
restriction to the pair vectors of a matching. For a list of
$2t$ vectors use the form
$$
    F_V(v_1,\ldots,v_{2t})=
      \sum_{\text{pairings }\pi}\ \prod_{ij\in\pi} V(v_i,v_j).
$$
This Pfaffian is multilinear and alternating. Indeed on two
equal arguments a term pairing them vanishes, and exchanging
their partners cancels the other terms in pairs. Its square
is the determinant of the restricted matrix. In characteristic
two this follows also by canceling determinant terms containing
cycles of length at least three by reversing the first such
cycle. Only fixed-point-free involutions contribute.

Consequently **any two alternating matrices admit a single
matching at which both attain their maximum ranks** over
within-block matchings. For each matrix separately take a
maximal-rank matching and a nonsingular principal minor of its
rank, which exists by [passing to the quotient by the radical](Fixed-Minors.md#keeping-a-principal-minor).
Apply simultaneous selection to the two Pfaffians of the
respective orders, with the profiles of those minors. Complete
the resulting matching arbitrarily within blocks. Both minors
survive.

## Six odd blocks

Suppose an antipodal coloring on the middle layer of six odd
blocks is quadratic on every count section, in point indicators.
For each triple $R$ of blocks take the count section rounding
up in $R$ and down in the other three blocks. Use any quadratic
representing this section. Its polar matrix on a partial
matching within blocks is well defined. Indeed each entry is
a second difference on two disjoint exchanges, obtainable by
completing the matching with one representative per block.

Let $r_R$ be the maximum matching rank on this section. Let
$\mathcal P_R$ be the set of profiles of nonsingular matchings
of size $r_R$. By antipodality these data agree for $R,R^c$.

**If there is no one-change geodesic to a complement, the ten
sets $\mathcal P_R$ indexed by complementary pairs of triples
are pairwise disjoint.** More strongly, for a profile in
$\mathcal P_R$, *every* matching of that profile is singular
on every other section $S\ne R,R^c$, even if $r_S>r_R$.

Indeed otherwise the two Pfaffians of order $r_R$ admit a
common witness of that profile. By [retaining a prescribed
minor](Fixed-Minors.md#a-test-with-six-odd-blocks) we can
complete to a monochromatic transversal path in $R$ without
losing either minor. The [strict rank comparison](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum)
is violated. The stronger assertion uses the **same profile**
in both forms. With unequal profiles simultaneous selection
still gives both largest ranks, but the repair for $R$ might
replace a pair needed only for $S$.

There are some immediate tests. The empty minor is nonsingular,
so all $r_R$ must be positive under failure. If $c_i$ is the
number of available pairs in block $i$, for each even $r$ the
number of complementary pairs of triples with $r_R=r$ is at most
$$
                     [z^r]\prod_{i=1}^6(1+z+\cdots+z^{c_i}).
$$
In particular, if $n=\sum_i c_i$ is odd, at most six can have
rank $n-1$, and if $n$ is even at most one can have rank $n$.

If in addition the coloring is **cubic** on the whole layer,
every $r_R$ is at least four under failure. If $r_R=2$, fix
two pairs witnessing it and complete the matching. The second
difference on those pairs is affine in the six representative
indicators. By the stronger assertion it would be one at
$R,R^c$ and zero on every other triple. This is impossible.
Complement invariance requires an even coefficient weight,
and adding the all-ones vector changes only the constant on
triples. Thus a nonconstant such function can be represented
with coefficient weight two. Among the ten complementary
pairs its two values occur four and six times.
