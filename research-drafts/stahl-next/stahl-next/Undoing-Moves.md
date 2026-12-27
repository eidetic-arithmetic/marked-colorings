# Undoing selected moves at one noise rate

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Rare errors](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions) ·
[Prediction over a range of rates](Noise-Posteriors.md#a-noise-inequality-with-a-choice-of-directions)

## The bound

Let $f$ be $2sn+3$ binary labels on the $n$-cube,
$s$ a nonnegative integer. Suppose opposite corners have
opposite readings and the Hamming distance on edges is at
most $2s+1$. Let $r$ be the first distance of excess at least
three over $2s$ times input distance. Then
$$
                        r\ll(n\log(2n))^{2/3}.                  \tag{1}
$$
This holds also on $J(2n,n)$ by restriction to a matching
cube and thus for every
[actual marked extension](Opposite-Slices.md#two-distances)
at arbitrary weights.

The proof uses the selected directions at a noisy corner.
If one is known to have moved, undo it. A robust version
of the same prediction applies at the new corner. Under
the unconditional law, the probability of a long sequence
of correct predictions decays geometrically.

## Robust comparisons

Use the notation of the
[small diameter argument](Rare-Error-Entropy.md#classes-of-small-diameter).
Put $h=r^2/(4n)$, and take $K\ge n/r$, $K=O(n/r)$
bounding the number of short directions, the length of
the extra list and the size of every error set $T(x)$.
Assume
$$
                         h\ge C K\log^2(2n)                   \tag{2}
$$
for a sufficiently large absolute $C$. We will derive
a contradiction. In particular every exact error set has
probability at most $e^{-h}$.

Let $X$ be uniform and let $Y$ be obtained by flipping
its bits independently with probability $p=1/(64K)$.
Call an error name rare if it occurs with probability at
most $e^{-h/4}$. Call $X$ blank if it does not have
exactly one rare error. By the proof of the
[shared set lemma](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions),
$$
     \Pr(X\text{ blank},\ |T(X)\triangle T(Y)|\le2)
                       \ll (K+1)^2 e^{-ph/4}.                 \tag{3}
$$
Indeed the shared rare name and infrequent intersection
events there cost at most $K e^{-ph/4}$ and
$(K+1)^2e^{-ph/4}$. At either endpoint a frequent
intersection with at most one additional nonrare name
costs at most $(K+1)^2 e^{h/4}(1+K e^{h/4}) e^{-h}$,
absorbed by (3) under (2).

Set $l=\lceil 4\log(2n)\rceil$. Except for probability
$O(n^{-6})$, whenever $X$ is blank we have
$$
            |T(X)\triangle T(Z)|>2
                  \quad\text{for every } d_H(Y,Z)\le l .      \tag{4}
$$
For a specified set of at most $l$ directions, flipping
these at $Y$ has likelihood ratio at most $p^{-l}$ relative
to the original joint law with $X$, by independence. There
are at most $(n+1)^l$ choices of the set. Thus (3) bounds
the failure probability by
$O((K+1)^2((n+1)/p)^l e^{-ph/4})$, giving (4) by (2).

## Following the predictions

Conditional on any $X$, with probability at least $1/2$
we have fewer than $r$ moves from $X$ to $Y$, moving
no short coordinate or owner of an error at $X$. The
three failure probabilities are at most $1/64$ each
by Markov's inequality and the union bound. Suppose also
that $X$ is blank and (4) holds.

Start at $Z=Y$. Some coordinate **still different**
from $X$ owns an error at $Z$. Otherwise the moving
lists pay the entire baseline and the errors cost more
than two additional changes by (4), impossible below
distance $r$. Undo the move in such a coordinate.
This only shrinks the differences from $X$, so the same
argument continues until $l$ moves have been undone.

Conditional on $Y$ under the original law, there are at
most $K^l$ sequences of $l$ distinct coordinates obtainable
by repeatedly choosing an error owner at the current corner
and flipping its bit. The sequences depend only on $Y$
and the given error sets. For each sequence the chance that
all its coordinates differ between $Y$ and $X$ is $p^l$,
by reversibility. Hence
$$
        \tfrac12\Pr(X\text{ blank})\le O(n^{-6})+(Kp)^l
                                        =O(n^{-6}).
$$

Label each vertex by its unique rare error or a blank.
By the [edge entropy calculation](Rare-Error-Entropy.md#entropy-of-the-unique-rare-name)
the entropy in bits is at least $(1-O(n^{-6}))h/4$ and
at most $3K+O(n^{-5})$, contradicting (2). This proves
$h\ll K\log^2(2n)$, which is (1).
