# A sphere bound for predictable exchanges

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Fixed matching paths](Local-Transfers.md#a-path-bound-with-fixed-pairs) · [Reversible folds](Reversible-Folds.md)

## The adaptive path theorem

Start at a uniform transversal $X$ of an arbitrary fixed
matching of $n$ pairs. Inspect the pair choices in order.
Before inspecting choice $i$, decide whether to include
$i$ in a set $I$, using any independent random seed and
all choices already inspected. Let $Y$ be obtained by
flipping exactly the pairs in $I$. The order of inspection
may itself be chosen adaptively from the same information.

For any binary coloring of the middle Johnson layer, the
expected minimum number of color changes on a shortest path
from $X$ to $Y$ is at most
$$
                    2\Pr(I\ne\varnothing)+\pi\sqrt{\mathbb E|I|}. \tag{1}
$$
One can require all intermediate vertices to have exactly
one empty pair and one full pair. Thus for a binary palette
at edge Hamming distance at most $2s+1$, with integer $s$,
$$
     \mathbb E D(F(X),F(Y))
                \le 2s\,\mathbb E|I|
                      +2\Pr(I\ne\varnothing)+\pi\sqrt{\mathbb E|I|}.
                                                                    \tag{2}
$$
The second conclusion uses the parity of the palette as
coloring. No antipodal condition is needed. As with the
fixed matching estimate, points outside the pairs may also
be held fixed.

## Keep the first selected pair empty

First fix the seed and $X$. If $I$ is empty the cost is zero.
Otherwise let $e$ be the first selected pair in the
inspection order, $J=I\setminus\{e\}$ and $m=|J|$. For
$m=0$ take the single exchange. For $m\ge1$ keep $e$
empty at every intermediate step. At distance $j$ from
$X$, $1\le j\le m$, use the uniform distribution on the
sets with one full pair in $J$, the opposite choice from
$X$ on $j-1$ other pairs of $J$ and the original choices
elsewhere, apart from $e$.

To pass from distance $j$ to $j+1$ for $1\le j<m$,
choose a uniform $j$-subset $B$ of $J$. Let the row $S$
have the pair $e$ empty, choices opposite $X$ on $B$,
and original choices on every other pair. Write $h_i(S)$
for the color, zero or one, of the set obtained by filling
the partial pair $i$. Filling a uniform member of $B$
gives the first required law, and filling a uniform member
of $J\setminus B$ gives the second. Couple these two
choices to minimize color disagreement. All cross choices
are adjacent, so the conditional cost is
$$
         \left|\frac1j\sum_{i\in B}h_i(S)
                  -\frac1{m-j}\sum_{i\in J\setminus B}h_i(S)\right|.
                                                                    \tag{3}
$$
The couplings concatenate by their common laws. Pay one
each for the first and last steps.

## The integral that removes the random subset size

Keep the seed and $X$ fixed. For $0<p<1$ take independent
Bernoulli variables $\xi_i$ of parameter $p$ on **all**
pairs and form the row above with $B=\{i\in J:\xi_i=1\}$.
The sum of the mean costs (3) is bounded by
$$
     \int_0^1
       \frac{\mathbb E_\xi
        \left|\sum_{i\in J}(\xi_i-p)h_i(S)\right|}
                       {p(1-p)}\,dp .                            \tag{4}
$$
Indeed, for fixed $B$ of size $j$ strictly between zero
and $m$, first move the absolute value outside its integral.
The two coefficients after integration are
$$
       \int_0^1 p^{j-1}(1-p)^{m-j}\,dp
          =\frac1{j\binom m j},\qquad
       \int_0^1 p^j(1-p)^{m-j-1}\,dp
          =\frac1{(m-j)\binom m j}.
$$
The endpoint subsets contribute nonnegative terms. We set
the integrand to zero if $I$ is empty.

Now average also over $X$. For fixed seed and all fixed
$\xi_i$, transform $X$ into a full vector of row choices by
flipping $X_i$ if $i\in J$ and $\xi_i=1$. The coordinate
of $e$, if any, is kept in the vector. This is a bijection.
Decode in the same inspection order, since at each step
both the next index and its membership in $J$ are known
before its bit is read. The full vector is therefore uniform
and independent of the coins. In addition $e$, or the fact
that it does not exist, is determined by that vector and
the seed alone. Indeed no bit has been changed up to and
including the first selection.

Condition on this full vector and the seed. The row $S$
and all $h_i(S)$ for $i\ne e$ are fixed when $e$ exists.
Read the $\xi_i$ in the decoding order. The next index and
its membership in $J$ depend only on coins already read,
so the sum in (4) is a sum of martingale differences.
Its second moment after averaging is at most
$p(1-p)\mathbb E|J|$, taking $J$ empty also when there
was no selection. Cauchy–Schwarz and
$\int_0^1 dp/\sqrt{p(1-p)}=\pi$ prove (1).

The independence used here is that of the coins from the
row vector. Conditioning instead on the final selected set
can reveal earlier signs and need not give uniform opposite
transversals on that set.
