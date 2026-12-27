# Integer signs also require a square-root error

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The order of the error in the [square-root inequality](Square-Root-Threshold.md#tests-for-one-sign)
is sharp even for an unweighted sum of odd signs, with $H$ equal
to the parity character. This strengthens the
[example with real coefficients](Fractional-Parity.md#the-real-sign-inequality-has-a-sharp-exponent).
The maximum edge distances, as opposed to their averages, are
essential to the price question.

## The example

Let $m=2s+1$ with $s\ge1$, take $m$ names, and form a sequence
$\gamma(-s),\ldots,\gamma(s)$ of subsets of $[m]$. The initial
set consists of the even numbers, of size $s$. Toggle the names
$1,2,\ldots,2s$ in that order, once each. The sizes alternate
between $s$ and $s+1$ and the Hamming distance between any two
sets in this sequence is the difference of their indices in
absolute value.

On the cube $\{-1,1\}^{2s}\times\{-1,1\}$ put
$$
     T(x)=\tfrac12\sum_{i=1}^{2s} x_i,\qquad
     P(x,+1)=\gamma(T(x)),\qquad
     P(x,-1)=\gamma(-T(x))^c .
$$
Take the $m$ odd signs $f_c$ indicating membership, with value
$-1$ for nonmembership. Their sum $H$ is a sign. Across every
edge it changes sign, so it is the parity character up to an
overall sign, which one can choose by complementing the sets.
In particular $J(H)=0$.

The first $2s$ directions have distance one on every edge.
In the final direction the distance at $x$ is $m-2|T(x)|$.
Consequently
$$
  J(H)+\sum_{c=1}^m (I(f_c)-1)
      =m-1-2\mathbb E|T|
      =m-1-2s\,4^{-s}\binom{2s}s.
$$
For the last equality sum over $T=j>0$ and use
$$
     j\binom{2s}{s+j}
       =s\left(\binom{2s-1}{s+j-1}-\binom{2s-1}{s+j}\right).
$$
The deficit from $m$ is asymptotic to $\sqrt{2m/\pi}$.

## Concentration in one direction

Even retaining a separate average bound in each direction cannot
suffice. In the first $2s$ directions take weights zero, and in
the last take common weight $s-\lfloor\mathbb E|T|\rfloor$. With
$d=\lfloor\mathbb E|T|\rfloor$ the budget $W+2d+1$ is $m$,
and every directional mean of $D_i+|T_i H|$ is at most one plus
twice the corresponding weight. This $d$ grows on the square-root
scale. At the central layer $T=0$ the last direction has distance
$m$, violating the pointwise bound as soon as $d>0$. Indeed the
[theorem on two weighted pairs](two-weighted-pairs.md#theorem)
excludes a genuine saving even with these marks.
