# Uniformly few errors from bounded additive distortion

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Mean point errors](Concentrated-Owners.md#a-preliminary-bound-on-the-sum-of-errors) ·
[Exterior sign matrices](Exterior-Half-Cube.md#a-lemma-on-sign-matrices) ·
[First excess](First-Excess.md#a-witness-within-half-the-diameter-plus-one)

## A binary cube stability theorem

Let $f:\{-1,1\}^n\to\{-1,1\}^N$ satisfy $f(-x)=-f(x)$.
Let $w_i$ be nonnegative real numbers. Suppose
$$
        \left|d_H(f(x),f(y))-\sum_{i:x_i\ne y_i}w_i\right|
                                  \le C                            \tag{1}
$$
for **every** $x,y$. After reversing some individual label
signs one can assign every label to a coordinate so that

* the sum of absolute discrepancies between the numbers
  assigned to the coordinates and the $w_i$ is $O(C)$, and
* **at every corner** at most $O(C)$ labels differ from the
  sign of their assigned coordinate.

All constants are absolute. In particular, neither large
weights nor rare failures of individual labels contribute
an additional factor. The proof first makes the assignment
under uniform measure. For the pointwise bound the same
assignment must survive biasing **every coordinate** towards
one particular corner.

## Swapping coordinates

Write $f_a$ for a label. For two corners $x,y$, form $z,z'$
by swapping any selection of coordinates between them.
For every such selection,
$$
                \|f(x)+f(y)-f(z)-f(z')\|_2^2\le24 C.              \tag{2}
$$
In fact for coefficients $(1,1,-1,-1)$ the square is the sum
over unordered pairs of minus four times the coefficient
product times their Hamming distance. The weighted input
distances cancel exactly since the input signs have zero
signed sum in each coordinate.

Take any product law $\nu$ on the cube with both signs
possible at each coordinate. Write $\delta_a(\nu)$ for
the squared distance of $f_a$ to the affine functions in
$L^2(\nu)$. Then
$$
                    \sum_a\delta_a(\nu)\le12 C.                 \tag{3}
$$
Indeed draw $x,y$ independently with this law, swapping
each coordinate independently with probability $1/2$.
Use products of the centered normalized coordinate functions
as an orthonormal basis. Constants contribute zero to (2).
On a nonempty set $S$ of coordinates the multiplier in
the expected square is $4-8\cdot2^{-|S|}$, since each of
the four cross pairs has correlation $2^{-|S|}$ on this
product. Different products have zero cross expectation.
Thus the multiplier vanishes on singletons and is at least
two for $|S|\ge2$.

## Assigning the labels

Let $\nu_0$ be the uniform law. Assign $f_a$ to the best
signed coordinate, reversing the label so that its owner
$i=i(a)$ predicts $x_i$. Its uniform error probability
$q_a$ is $O(\delta_a(\nu_0))$.

Here are details for the dimension-free constant. Oddness
removes the constant term. If the squared error $\delta$
of the linear projection $g=\sum b_i x_i$ tends to zero,
then $\mathbb E g^2\to1$ and $\mathbb E g^4\to1$ by
Cauchy–Schwarz on $g^4-f_a^4$ and $\mathbb E g^6\le15$.
The identity $\mathbb E g^4=3(\sum b_i^2)^2-2\sum b_i^4$
forces $\max b_i^2\to1$, hence $q_a\to0$. The projection
of $f_a-x_i$ onto the linear span has norm $O(q_a^{3/4})$
by testing against a unit linear form and using its fourth
moment bound of three. So $4q_a\le\delta+O(q_a^{3/2})$,
as required for small $\delta$. All remaining $\delta$
are bounded away from zero. Thus $Q=\sum q_a=O(C)$.

Write $w'_i$ for the assignment counts. For any set $I$
of axes flip precisely these axes at a uniform corner.
The expected distance differs from $\sum_{i\in I} w'_i$
by at most $2Q$. Applying (1) with $I$ the positive and
then negative discrepancy sets gives
$\sum_i |w'_i-w_i|\le2C+4Q$.

## Bias towards a single corner

Fix $x$ arbitrarily. Take $y$ uniform, swapping independently
with probability $1/2$ as above. Now both $z,z'$ have the
product law $\nu_x$ assigning probability $3/4$ to agreement
with $x$ at each coordinate.

Call a label bad in this trial if $f_a(y)\ne y_i$ or
$f_a(x)+f_a(y)\ne f_a(z)+f_a(z')$. The sum of the bad
probabilities $\eta_a$ is at most $Q+6C$ by (2), since
a nonzero defect in a sign sum has magnitude at least two.

For **each** label wrong at $x$, we claim
$$
                          \eta_a+\delta_a(\nu_x)\gg1 .          \tag{4}
$$
Otherwise take a sequence along which both vanish. Multiply
the sign by the fixed $x_i$, so its value at $x$ becomes
$-1$. In trials that are good for this label the following
rules hold.

* If $y_i=x_i$, both new corners have this same bit and
  the two new signs are opposite.
* If $y_i=-x_i$, both new signs are $-1$, and exactly one
  new corner agrees with $x_i$.

The two new corners are exchangeable. Thus for $z_i=-x_i$
the conditional probability of sign $+1$ tends to zero,
while for $z_i=x_i$ it tends to $1/3$. Indeed the total
probability of sign $+1$ tends to $1/4$ and the agreement
probability is $3/4$.

An affine approximation with vanishing squared error is
accurate on both halves, each of positive fixed measure.
On the first half its variance must tend to zero, hence
also on the second, since conditioning one coordinate of
a product measure leaves the variance of every affine
function independent of the value fixed. This contradicts
the limiting sign variance $8/9$ on the second half,
proving (4). Summing (4) using (3) proves the theorem.
