# Boundedly many point errors outside a small exceptional set

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[Uniform assignment on the middle layer](Uniform-Point-Errors.md#the-stability-theorem) ·
[The fourth unit of deficit](Three-Lost-Units.md#result)

## The result

Suppose an actual marked saving on $KG(2n,n-1)$ has
been equalized by stars to weight $s$ and extended
monotonically and complementarily. Put
$$
          E(X,Y)=|P(X)\triangle P(Y)|-2s d(X,Y)
$$
on the middle layer and let $t$ be the first distance
of excess at least five. There are absolute positive
constants $C,c$ such that if
$$
                           t\ge C\sqrt{n\log(2n)},
$$
then one can retain disjoint lists of at most $s$ names
per point with all the following properties.

* The total shortage below $s$ and the number of names
  outside the lists are each at most $C$.
* Predict each retained name by **positive** membership
  of its point. Except on a fraction at most
  $\exp(-ct^2/n)$ of the middle layer, at most $C$ of
  these predictions are wrong.
* The same bound holds separately on the sites of
  size $n-1$ and their complements of size $n+1$.
  One can even use the original demanded palettes
  on the lower sites after adjoining the equalizing stars.

The middle-layer conclusion uses a bounded first
absolute moment of the excess against a random second
set at a given first set, together with a mean estimate
over pairs. It handles arbitrarily large weights.

## Mean error and assignment counts

Let $X,Y$ be independent uniform middle sets. By
[the fourth unit of deficit](Three-Lost-Units.md#result),
uniformly over the distance, the probability of $E\le-4$
is at most $2n\exp(-c_0t^2/n)$ for an absolute $c_0>0$.
By complementation the same bound holds for $E\ge7$.
We have $|E|\le n+3$ everywhere by the edge bound and
complementation. Increasing the initial constant gives
$$
    \mathbb E(|E(X,Y)|\mid d(X,Y)=j)\le 7\quad (0\le j\le n).
                                                                  \tag{1}
$$

Use the [mean assignment argument](Uniform-Point-Errors.md#one-assignment-in-mean)
with the bound (1) at $j=\lfloor n/4\rfloor$. It gives
one signed owner per name and mean $O(1)$ errors. This
uses the Johnson spectral estimate and rounding there,
which only require the mean upper estimate at that
distance. We may take $n$ sufficiently large by the
hypothesis. The [orientation argument](Uniform-Point-Errors.md#the-stars-have-the-positive-orientation-at-the-sites)
also uses only the mean estimate to show there are $O(1)$
negative orientations. Indeed at a random lower site
the mean number of names not supplied by positive owners
inside the site is $O(1)$. A positive owner outside or
a negative owner inside gives an error at at least $n$
of the $n+1$ extensions. For a negative owner outside,
if its label is present it must err on the extension
by that point, and the probability of this is at most
twice the label's mean error. Comparing mean supply
with the demand $s(n-1)+1$ proves the assertion.
Reverse all negative predictions. Their cost remains
$O(1)$ in mean.

Write $s+a_i$ for the assignment counts, so $\sum_i a_i=3$.
The distance of the predictions on $X,Y$ differs from the
actual distance by at most the total errors there.
Thus with $x_i,y_i$ the membership signs,
$$
   \mathbb E\left|\sum_i a_i x_i y_i\right|=O(1),              \tag{2}
$$
since $2\sum_{i\in X\triangle Y} a_i=3-\sum_i a_i x_i y_i$.

For any real coefficients $b$ write $b^\circ$ for their
orthogonal projection off the constants. We use
$$
         \mathbb E_Y\left|\sum_i b_i y_i\right|
                         \gg \|b^\circ\|_2.                   \tag{3}
$$
The second moment is $2n\|b^\circ\|_2^2/(2n-1)$ by the
covariance of balanced signs. For the fourth moment
choose a uniform matching and a random transversal.
Conditional on the matching the sum has independent
signs with coefficients $b_i^\circ-b_j^\circ$ for matched
pairs. Their squared sum is at most $2\|b^\circ\|_2^2$,
so the fourth moment is at most $12\|b^\circ\|_2^4$.
Interpolation gives (3).

Use (3) in (2) with $b_i=a_i x_i$. We have
$$
 \mathbb E_X\|b^\circ\|_2^2
   =\|a\|_2^2-\frac1{2n}\mathbb E_X\left(\sum_i a_i x_i\right)^2
   \ge\left(1-\frac1{2n-1}\right)\|a\|_2^2 .
$$
As $\|b^\circ\|_2\le\|a\|_2$, this gives $\|a\|_2=O(1)$.
Integrality gives $\sum_i |a_i|=O(1)$. Retaining at most
$s$ labels per point therefore leaves only $O(1)$ outside,
with total shortage $O(1)$ as well.

## Holding one set fixed

Write $m_i(X)$ for the number of errors on the retained
list of point $i$. Fix $X$ and replace the retained names
at the second set $Y$ by their predictions. A wrong name
at $X$ contributes $+1$ to excess over its prediction
when $x_i=y_i$, and $-1$ otherwise. The labels outside
the lists and the shortages cost $O(1)$, and restoring
$Y$ costs $O(1)$ in expectation. Consequently
$$
     \mathbb E_Y \left|\sum_i m_i(X)x_i y_i\right|
                 \le O(1)+\mathbb E_Y |E(X,Y)| .
$$
Since $m_i(X)\ge0$ and exactly $n$ of the $x_i$ have
each sign,
$$
         \left|\sum_i m_i(X)x_i\right|
                   \le\sqrt n\,\|m(X)\|_2 .
$$
The projected coefficient norm in (3) is therefore
at least $\|m(X)\|_2/\sqrt2$. By integrality,
$$
             \sum_i m_i(X)\ll (1+\mathbb E_Y |E(X,Y)|)^2.       \tag{4}
$$
The expectation on the right is at most seven unless
the conditional probability of excess outside $[-3,6]$
exceeds $1/(n+3)$. By Markov's inequality the fraction
of exceptional first sets is at most
$4n(n+3)\exp(-c_0t^2/n)$.

For the site assertion, outside a further factor $n+1$
in exceptional probability every middle extension of a
lower site $S$ is good. If an owner outside $S$ supplies
a retained name there, at least $n$ of these extensions
are in error on it. Thus $O(1)$ such names occur, also
allowing the $O(1)$ names outside all lists. The demand
then gives at most $O(1)$ missing predictions. Use
complementation for the upper sites. Increasing $C$ and
decreasing $c$ absorbs all the polynomial factors.
