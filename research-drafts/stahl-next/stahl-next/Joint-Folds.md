# Compatible clock folds on overlapping products

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Common clock construction](Clock-Folds.md#construction-and-proof)

## Comparison parameters on one probability space

Begin with a palette on the $n$-sets of $2n$ points at
exchange cost at most $2s+1$, opposite at complements.
Designate $s$ distinct labels at each point with all lists
disjoint. Write $F$ for the remaining labels and $e_c(x)$
for the discrepancy modulo two between designated label
$c$ and its owner's point bit.

For each complete matching $M$ there is a jointly defined
random binary list
$$
                A_M(x,q),\qquad x\text{ a transversal of }M,
                  \quad q\in[0,1]^{2ns}
$$
of length $|F|$. A single random seed suffices for **all**
parameters and matchings. Writing $d_M$ for distance on
the matching cube, one has
$$
 \begin{aligned}
 A_M(-x,q)&=\mathbf1-A_M(x,q),&
 A_M(x,e(x))&=F(x),\\
 \mathbb E D(A_M(x,q),A_M(y,q'))&\le
             d_M(x,y)+\|q-q'\|_1.                              \tag{1}
 \end{aligned}
$$
The first line holds for every realization. Consequently
all maps agree over any intersection of the cubes along
the graph of $e$. As maps into the binary lists with
expected Hamming distance they are continuous in the
comparison parameter.

For the proof use the same clocks of rate one for the
designations and the stop symbol, with a fresh independent
uniform $[0,1)$ mark at each ringing. When clock $c$ rings,
activate at a state $x$ if
$$
                  e_c(x)\ne\mathbf1_{\{\text{mark}<q_c\}}.
$$
On activation flip the current matching pair of the owner.
At fixed $q$ the discrepancy between the activations at two
states is precisely the discrepancy of the error bits.
Thus [the common clock proof](Clock-Folds.md#construction-and-proof)
applies unchanged, giving the required cube edge bounds.
The symmetry and agreement follow immediately.

For parameters $q,q'$ take a state maximizing the expected
output distance between the two systems started at that
same state. At a common activation or common stay the new
expected distance is at most the maximum. At a single
activation it is at most one more than the maximum by
the bound for a cube edge in one system, with the same
future random word used for the triangle inequality.
The total rate of the latter events is $\|q-q'\|_1$, so
conditioning at the first ring gives the same bound on
the maximum. This proves (1).

## Successive blocks with new comparisons

A weighted list of bits uses Hamming distance with arbitrary
nonnegative weights. The clock argument works verbatim for
weighted lists if each clock has the weight of its error
as rate and total activation discrepancies are measured
with these weights. Moreover the output can itself be used
as a weighted list, by indexing bits by **both** the seed
and the original name and multiplying their weights by
the seed probabilities. For a fixed finite collection of
parameters this is just a finite list, since there are only
finitely many resulting tables on a finite domain. The
samplewise complement rule is essential for this step.

In particular, take any partial matching $P$ and first
[fold just its pairs](Clock-Folds.md#the-antipodal-matching-application).
Write $H$ for the resulting weighted list, retaining all
unmatched designations and all of $F$, and $H_F$ for its
restriction to the latter names. The domain consists of
one choice on every pair of $P$ times the Johnson layer on
the remaining points. In $H$ all labels are opposite, the
old pair steps cost at most one and the remaining Johnson
steps at most $2s+1$.

Take any family of completions of $P$. For a remaining
designation $c$, including its seed index, let $b_c(x)$
be the bit in $H$ modulo its owner's point bit.
One can make a new comparison choice for every such index.
In each completion use the weighted construction of (1)
with these $b_c$ as errors, using the old pair steps as
transverse edges. Indeed each newly moving pair has total
designation weight $2s$, while on each old pair step the
unmatched point bits are fixed. Thus the two inequalities
of [the coupled contraction](Clock-Folds.md#the-coupled-contraction)
hold, with transverse bound one. The new folded lists have
expected cost at most one on every pair step. This can be
iterated, adding blocks in any specified order.

Suppose a state $w$ belongs to all the chosen completions.
Choosing $q_c=b_c(w)$ after the first fold produces lists
$B_M$ for all these completions with
$$
 \begin{gathered}
                  B_M(w)=H_F(w),\qquad B_M(-w)=H_F(-w),\\
 \mathbb E D(B_M(x),H_F(x))\le
           \sum_c p_c |b_c(x)-b_c(w)| .                       \tag{2}
 \end{gathered}
$$
Here $p_c$ are the weights in $H$, and the expectation is
over the second fold, using weighted distance. The first
line holds seed by seed for this fold. For the second line
compare in (1) with the parameters $b_c(x)$, using the
weighted version. Thus two completions at a common $x$
differ by at most twice the right side in expected distance.
There is exact agreement on the entire common fiber where
$b(x)=b(w)$, even if the comparisons used on $P$ did not
preserve $w$ at the first stage.

These agreements require a common choice of the first
block and first fold. They give no automatic identification
of the outputs at all common states of two completions.
