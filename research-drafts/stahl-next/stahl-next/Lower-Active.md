# Trimming cores at a deficient four-set

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On sixteen points suppose $7+W$ intersecting five-families supply
$1+e(S)$ at each five-set for arbitrary nonnegative integer weights
of sum $W$. Fix a [deficient four-set](Lower-Deficient.md#theorem)
$X$ and use $Y,M,m,z,s_y,a_y$ from the
[singleton count](Lower-Single-Empty.md#how-many-singleton-colors-can-be-missing).
Suppose $M$ contains no five-set. Then **at least ten of the twelve
entries $a_y$ are positive**.

If the weights on $X$ are bounded by a permutation of $(2,1,1,1)$,
the only remaining lists $M$ are
$$
         344\quad(z=3),\qquad 444\quad(z=3,4).
$$
Some of these cases could still be impossible. The weight condition
holds in every [minimum-mass first failure](Lower-Cores.md#two-deleted-marks).
In that setting this leaves just three possible pairs of a list and
an empty-core count at a deficient trace having no five-extension
choice.

## Assigning just the necessary incidences

The [exclusion of four or more larger cores](Lower-Options.md#four-or-more-larger-cores)
is independent of the marks. We have $z\ge2$ by
[the surplus argument](Lower-Surplus.md#theorem). Since
$\sum_{K\in M}(|K|-1)\ge5+z$, two cores of size at most four
are insufficient. Thus $m=3$, $a(Y)=8+z$, and at most one of
the cores is a pair.

For every $v\in Y$, put the other eleven points on a cycle making
all surviving cores unstable. Put the pair first if needed and
use the [cycle lemma](five.md#a-general-cycle-lemma).
The eleven five-sets of alternate points, one per start, have
successive sets disjoint. Every point occurs five times and each
empty-core family occurs at most five times. As in the
[support bound](Lower-Split.md#consequences-for-the-support),
$$
                 5(8+z-a_v)-44\le5z,
$$
so $a_v\ge0$.

Write $P=\{y:a_y>0\}$ and $p=|P|$. At each $y$ keep any $a_y$
occurrences among the cores containing $y$. There are enough by
[the extension count](Lower-Deficient.md#a-covering-condition-on-the-cores).
This gives three subsets $K_1,K_2,K_3$ of the corresponding cores,
called rows below. The row sizes total $8+z\ge10$ and each is at
most four, so each is at least two. **The rows may be used to
exclude colors on $Y$**. A member on $Y$ in the corresponding
color must still contain the entire row. No assertion about a
member meeting $X$ is needed.

For any five-set $S\subseteq Y$ the empty-core colors must supply
at least
$$
                a(S)-4-\#\{i:K_i\subseteq S\}.                \tag{1}
$$
The cliques on the rows therefore have independence number at most
six. If a seven-set meets each row at most once, take its complement
in $Y$. Each row meeting the seven-set loses one point and each
other row contributes one to the subtracted term in (1). Thus (1)
is $8+z-4-3=z+1$. It follows that $p\ge8$. Indeed at $p<7$ take
the outside points and one in $P$. At $p=7$ there are only
$3\binom42=18$ edges available for the 21 pairs, so take two
nonadjacent points and all five outside.

## A matching for eight or nine positive entries

The following argument also works for three rows of arbitrary
sizes with the given incidence counts, provided they have disjoint
pairs of representatives and, when $p=9$, each row contains a
point of entry one and at least four points of $P$ have entry one.

Suppose $p=8$ or $9$. By Hall's theorem choose disjoint pairs,
one in each row. Indeed each row has at least two points, any
two cover at least $p-4\ge4$, and together they cover $P$.
Add a fourth pair on unused points of $P$. When $p=9$ let $o$
be the one unused point. In that case each row has a point of
entry one since
$$
              \sum_{y\in P}(a_y-1)=z-1,\qquad
              |K_i|\ge 8+z-8=z.
$$

For $T\subseteq P$ put $\mu(T)=a(T)-|T|$. Let $A,A'$ be opposite
full choices of the four pairs. For $p=8$ take any two distinct
$v,w$ outside $P$ in $Y$. Neither $A+v$ nor $A'+w$ contains a
row. Their lower bounds (1) sum to
$\mu(A)+\mu(A')=z$. For $p=9$ take $A+o$ and $A'+w$ instead,
with any $w\in Y\setminus P$. Now the sum is
$\mu(A)+a_o+\mu(A')=z$. In both cases the sites are disjoint,
so both bounds are exact. **Every singleton family centered at
a point of either site must serve that site.**

Pair $X$ internally. Consider a five-set $E$ on the twelve paired
points taking at most one per pair. Put $T=E\cap P$, so $|T|=3$
or $4$. If $y\in Y\setminus T$, choose $A$ extending $T$ and
avoiding $y$. Complete $A'$ as above to include $y$ if it is
outside the eight paired points, exchanging the roles of $A,A'$
in the construction as necessary. This gives a site disjoint from
$E$ requiring every singleton family centered at $y$. The singleton
families can thus pay at most
$$
                       s(T)=e(T)-\mu(T)
$$
at $E$.

At most $\mu(T)$ empty-core families can serve $E$. For $|T|=4$
use the opposite choice with $w$ for $p=8$ or with $o$ for $p=9$.
It already needs $z-\mu(T)$ of them. For $|T|=3$ the complement
$P\setminus T$ contains at most one row, since $T$ misses just
one of the four pairs. At $p=8$ use this five-set in (1) to get
at least $8+z-a(T)-4-1=z-\mu(T)$. At $p=9$ drop one point of
entry one, choosing it in the contained row if present. Such a
point exists even if there is no contained row, since $z\le4$
gives at most three points of $P$ with higher entries.
The resulting five-set contains no row, giving the same bound.

Only the three row families and the $e(X)$ families absent from
$Y$ remain to supply $1+e(E\cap X)$ on this matching. This
contradicts [the matching price](paired-steps.md#theorem).

## The remaining lists

With $p\ge10$ and $z=2$ all ten entries on $P$ are one. The
[split-edge argument](Lower-Split.md#consequences-for-the-support)
excludes this whenever the four weights have the stated bound.
For $z\ge3$ the three core sizes sum to at least eleven and at
most twelve, giving the lists in the theorem. At $z=3$ the trimmed
rows have sizes $344$, even for original list $444$. At $z=4$
they have sizes $444$. Thus for occupancy questions on $Y$ only
two lists need to be studied.
