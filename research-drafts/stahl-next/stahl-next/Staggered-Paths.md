# Staggered paths on the weighted directions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Fix a perfect matching on $2k+2$ points, $k\ge2$, and retain the
$k$-sets taking at most one point per pair, with disjointness for
adjacency. Give the points nonnegative integer weights of sum $W$
supported on $t$ pairs. There is an absolute $C_0$ such that for
every positive integer $d$ satisfying
$$
          2d+1 > C_0 t\sqrt{\frac{\log\log(t+3)}{\log(t+3)}}
$$
the price of $d+e(S)$ is at least $W+2d+2$. For $d\le k$ this
is exact by the Kneser upper bound and added stars, also for all
$k$-sets on the ground with marks on any $2t$ points.

This bound is uniform in the number of unweighted pairs. It improves
the asymptotic range of [simultaneous tree collisions](sparse-directions.md#the-result)
by applying the [square-root estimate](Square-Root-Threshold.md#tests-for-one-sign)
on many small cubes. The main point is to use the full distribution
of diagonals in those cubes while starting from a much shorter list
than all the corners in the weighted directions.

Here is a more flexible statement. Given positive integers $a,L,v$
with $aLv\le t$, set
$$
                 u=Lv,\qquad e=t-au .
$$
With $C$ an absolute constant, a saving to $W+2d+1$ implies
$$
          2d+1 \le e+a(v-1)+C u\sqrt a+\sqrt{2(2L)^a}.            \tag{1}
$$

## Opposite corners of an arbitrary face

Consider the complementary palettes from
[the matching reduction](paired-steps.md#the-two-diagonals-of-a-square),
with weights equalized to $s_i$ on each pair and $N=2\sum_i s_i+2d+1$
names. Across an edge of direction $i$ the Hamming distance of
the palettes plus $|T_i H|$ is at most $2s_i+1$, where
$H(x)=2|P(x)|-N$. In any face on $a$ directions $A$ we claim
$$
         \mathbb E_x D(P(x),P(x^A))
            \le 2\sum_{i\in A}s_i+C\sqrt a,                     \tag{2}
$$
with $x$ uniform in the face. Here $x^A$ denotes flipping all
coordinates of $A$. Only the edge inequalities on that face and
the oddness of the integer values of $H$ are needed.

We give the details of the extension of
[the test inequality](Square-Root-Threshold.md#tests-for-one-sign)
needed for a face. In that proof replace the last requirement on
the tests by
$$
        B(f)=\sum_i\mathbb E[|\partial_i f|-V_i\partial_i f]
                    \ge \Pr[f(x)\ne f(-x)]
$$
for **every** sign $f$ on the local cube, with $-x$ denoting its
local opposite. The right side is $\sum_{j\text{ odd}} W_j(f)$ by
Walsh expansion. All estimates through
[the spectral bounds (4)](Square-Root-Threshold.md#spectral-consequences)
already apply. Near signed coordinates the same argument gives
$B(f)\ge1$. Also exclude signs near constants. If
$t'=1-\mathbb E[f\sigma]\le t_0$ for a constant sign $\sigma$,
apply the [same small-set estimate](Square-Root-Threshold.md#near-a-signed-coordinate)
to $f-\sigma$. This gives at least $t'$ of squared mass at degrees
$\ge M_0$, hence $B(f)\ge4t'$ by (4), while opposite points
disagree with probability at most $t'$.

In all remaining cases the squared mass at degrees $\ge2$ is bounded
below by an absolute $\kappa>0$. Indeed if it tended to zero the
affine projection $\ell=c_0+\sum_i c_i x_i$ would have fourth moment
tending to one, as in the
[linear projection argument](Square-Root-Threshold.md#a-uniform-gap-in-degree-one).
For its even moments we may insert an independent sign on $c_0$,
by symmetry of the remaining sum. Thus the same formula including
$c_0$ forces one coefficient to tend to unit magnitude, impossible.
If $B(f)$ is below the required right side, it is below one.
In the [smooth test (5)](Square-Root-Threshold.md#a-smooth-test-when-the-energy-is-small)
the multiplier $2(1-2^{-j})$ exceeds $\mathbf1_{j\text{ odd}}$
by at least $3/4$ at every degree $j\ge2$, and equals it at degrees
zero and one. Consequently (5) holds with its leading one replaced
by $\sum_{j\text{ odd}}W_j(f)$. The estimates making the errors
smaller than $3\kappa/4$ are unchanged. This proves the extension
with absolute constants.

Apply it to the signs of membership in each name, with tests for
$h=\operatorname{sgn} H$. As in the proof of the test inequality,
$J(H)+\sum_i\mathbb E[V_i\partial_i H]\ge a-C\sqrt a$.
The sum of the disagreement probabilities is the left side of (2).
Adding the edge bounds on the face gives (2).

## Few starting choices

Call the $t$ designated directions paid and all others free.
Split $au$ paid directions into $a$ lists of length $u$. Keep
the other $e$ paid choices fixed for now. In each list form
the periodic walk $Z(p)$ that starts with all signs positive and
flips directions in list order repeatedly. Its period is $2u$ and
$Z(p+u)=-Z(p)$. Indices are always taken modulo $2u$.

In each list independently choose an initial index $p$ uniformly
from
$$
                         0,v,2v,\ldots,(2L-1)v .
$$
This gives $(2L)^a$ paid starts $\alpha$. Write $z$ for free
choices and
$$
      \delta_\alpha(z)=D(P(\alpha,z),P(\alpha,-z))
                    =N-D(P(\alpha,z),P(-\alpha,z)).
$$
By [simultaneous collisions](sparse-directions.md#simultaneous-collisions)
there is a fixed $z$ at which the mean of these $\delta_\alpha$
is at most $\sqrt{2(2L)^a}$. Indeed for each start the map in the
free directions lifts to a tree with steps of length at most one.
When there are no free directions all the $\delta_\alpha$ vanish.

## Simultaneous steps

Keep this $z$ fixed. In each list choose a delay $j$ uniformly
from $0,\ldots,v-1$ and an orientation $\sigma=\pm1$ uniformly,
all choices independent of each other and of the initial indices.
From tick $j$ through tick $j+u-1$ inclusive, take one step of
$Z$ at each tick, moving in orientation $\sigma$. Outside these ticks
the list stays fixed. The list ends at its opposite and flips
each of its directions once. After all lists finish, flip the
remaining $e$ directions one at a time.

At each tick $q$ with $v-1\le q\le u-1$ all lists step.
In one list write the edge traversed as $Z(i),Z(i+1)$, indexed
in the positive direction. Then
$$
          i=p+q-j\quad (\sigma=+1),\qquad
          i=p-q+j-1\quad (\sigma=-1).
$$
In either case $i$ is uniform modulo $2u$ since $p$ is a uniform
multiple of $v$ and $j$ is uniform on the residues. Thus after
conditioning on all the edge indices at this tick, the orientations
remain independent and fair. The joint step is between uniform
opposite corners of the face on the $a$ directions of these edges.
Apply (2) conditionally. The mean cost of this step is at most
twice the sum of the corresponding common weights plus $C\sqrt a$.

At other ticks bound the distance by taking the individual
flips separately. Outside the $u-v+1$ ticks just analyzed,
there are $a(v-1)+e$ individual flips. Since each paid direction
is used once, the triangle inequality gives
$$
 N-\sqrt{2(2L)^a}\le
    \mathbb E_\alpha D(P(\alpha,z),P(-\alpha,z))
 \le 2\sum_i s_i + C u\sqrt a+a(v-1)+e .
$$
This proves (1).

For sufficiently large $t$, take
$$
 a=\left\lfloor\frac{\log t}{\log\log t}\right\rfloor,\quad
 L=\lceil\sqrt a\rceil,\quad v=\left\lfloor\frac{t}{aL}\right\rfloor .
$$
Then $e<aL$, $a(v-1)\le t/L$, $u\sqrt a\le t/\sqrt a$ and
$(2L)^a=t^{1/2+o(1)}$. This proves the stated asymptotic.
For bounded $t$ adjust the constant using
[the result when $t\le2d$](sparse-directions.md#the-result).
