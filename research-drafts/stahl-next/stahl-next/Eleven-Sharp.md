# The price of one saving on eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Give eleven points nonnegative integral weights of sum $W$.
At each five-set $S$ require $1+e(S)$ names, where $e(S)$
is its weight. Each name is an intersecting family.
With $W+2$ names the minimum number of missing incidences,
counting multiplicities, is **100**.

Thus for every positive integer $q$, at fold $5q-4$ with arbitrary additional weights the
price $11q-8+W$ survives any 99 missing incidences, and some
100 losses save one name. Apply the theorem with $q-1$ added
at each point. The upper construction uses all weight stars and
[two disjoint majorities](Opposite-Shifts.md#theorem).
For full coverage use the weight stars, two further stars
at distinct points and one color on the five-sets avoiding
those points. They lie on nine points and hence intersect.

The proof of the lower bound is computer-assisted. Combine
[the reduction to three classes](Eleven-Structure.md#reduction)
with the following inequality. The integer calculations
are in [the verifier](eleven_orbits.py).

## A three-class inequality

Take three intersecting families $F_i$ each of diversity at
least eight. Put $L_i=210-|F_i|$ and $C=L_1+L_2+L_3$.
Suppose $C\le57$. For every point $v$,
$$
  \sum_{S}\left(1+[v\in S]-\sum_{i=1}^3 [S\in F_i]\right)_+
       \ \ge\ 100+\left\lfloor\frac{2(57-C)}3\right\rfloor .    \tag{1}
$$
The extra term pays for the exceptional memberships spent in
replacing all other classes by stars.

Suppose the loss is at most $B=99+\lfloor2(57-C)/3\rfloor$.
Enlarge to maximal families and recompute $C,B$. The loss
cannot rise, $B$ cannot fall, and diversity, the least number
of members avoiding any point, cannot decrease. Sort by charge.
The bounds of [the reduction](Eleven-Structure.md#reduction)
apply directly. In particular, with $U$ from the
[two-family table](Opposite-Shifts.md#finite-check),
$$
 14\le L_1\le L_2\le L_3\le29,\qquad
              g_i\ge462-B-U(C-L_i).
$$
Indeed replacing a class by a star at a maximum-degree point
$x$ costs at most $g_i$ further losses. For $x=v$ use the
table. For $x\ne v$ the 126 complementary pairs off $x$
each require three names from the other two classes. Thus
$g_i\ge126-B$, at least as strong since $U\ge336$.

## Locating a pair or triple

For either of the two smallest charges specify a center $x$,
a point of maximum degree, and sometimes a set $T$ of size
$m=2$ or $3$ off it. We need upper bounds on two counts
$$
 \#\{S\in F:x\notin S,\ T\not\subseteq S\},
 \qquad
 \#\{S\in F:x\in S,\ S\cap T=\varnothing\}.
$$
When no set is specified we retain the center alone.

Write $f=210-L$, $M=f-g$, $p=f-126$, $\mu=5f/11$. Each degree
lies in $[p,M]$ by complementary pairs, so $M\ge\mu$.
As in the [triangle calculation](losses-eleven.md#a-class-close-to-a-triangle),
the four-shadow and degree-variance bounds give
$$
 K(g,5,4)\le L+g,\qquad
 V=63(9f^2/462-3f)\le\sum_z(d_z-\mu)^2
 \le11(M-\mu)(\mu-p).                                        \tag{2}
$$
These necessary bounds also test the possible diversities
for the third class. Here $K(u,a,b)$ denotes the Kruskal–Katona
lower bound for the $b$-shadow of $u$ distinct $a$-sets.

Suppose at least $r$ of the $g$ exceptions off $x$ contain $T$.
The first count is at most $g-r$. The second is at most
$$
                       \binom{10-m}4-K(r,5,4).                 \tag{3}
$$
Indeed complements of these $r$ exceptions on the ten points
avoid $T$. Their four-shadow forbids extensions through $x$.
When $r=g$, all sites through $x$ meeting $T$ are forced by
maximality. The second count then equals
$\binom{10-m}4-g-L$. A negative upper bound excludes the case.

To find such a $T$ use either of the following two tests.

* The [two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
  with ten points off $x$, charge $L$ and the
  [listed slopes](wide_fourteen.py) can force $m$ points each
  present in at least $g-t$ exceptions. Take $r=g-mt$. Failure
  to prove a bound in this test imposes no restriction.
* For $g\ge35$, if an integer $a\le90\le M$ satisfies
  $V>11(a-\mu)(\mu-p)+2(M-a)(M-p)$, at least three degrees
  exceed $a$, by summing $(d_z-a)(d_z-p)$. Take the greatest
  such $a$ in $[0,90]$, using zero by default since $p>0$.
  Besides $x$ take two of these points. For their degrees
  $d,b$ in the exceptions, run the same
  [degree intervals and two-point shadow comparison](losses-eleven.md#a-class-close-to-a-triangle)
  as in the triangle calculation, replacing the threshold
  91 by $a+1$. In detail each such $d$ must satisfy, for $D=L+g$,
  $$
     \max(a+1,84-D+\max(K(d,5,4),g-d)+d)
        \le\min(M,84-K(g-d,4,3)+d).
  $$
  Retain common counts from $\max(0,d+b-g)$ to
  $\min(d,b,56)$ with four-shadow bound at most $D$. Their
  minimum gives $r$ for a pair. An empty range over all
  choices rules the diversity out.

The routine `structure` selects one proved bound or keeps
just $x$. It suffices to consider one pair or triple of
the specified quality, with arbitrary placement. The points
found by different tests may be different.

## One placement for all colors

For each triple of charges keep the surviving diversities.
For each of the two smaller charges group choices of the
same $m$, using $m=0$ for no set. Take the entire diversity
interval from the smallest to the largest and the two largest
outlier allowances in the group. These relaxations preserve
every possible coloring. In each group pair consider **all**
placements of the two centers and the two sets $T$, including
coincidences, subject to each center avoiding its own $T$.
We may fix $v$ and the first $T$ up to whether $v$ lies in
it. A group whose entire diversity interval is below $126-B$
must have its center at $v$.

Partition the points by the five indicators of belonging to
$\{v\}, T_1,\{x_1\}, T_2,\{x_2\}$. The cell sizes $c_j$
with these indicators specify the placement up to permutation.
Under permutations within cells a site has orbit $u$ given
by its cell counts, with multiplicity
$$
          M_u=\prod_j\binom{c_j}{u_j},\qquad
          \sum_j u_j=5.
$$
Write $d_u=1+[v\text{ is present}]$ for its demand.
Orbits $u,w$ have disjoint representatives just when
$u_j+w_j\le c_j$ everywhere. Average each class indicator
over the permutations to get $z_{iu}\in[0,1]$. Necessarily
$$
                 z_{iu}+z_{iw}\le1
$$
on each such pair in each class, including $u=w$. Indeed
one can use the same random permutation of both disjoint
representatives. This requires no symmetry of the coloring.
The class sizes, numbers off the centers and both outlier
counts are sums of $M_u z_{iu}$ over the indicated orbits.

First impose these inequalities, the size lower bounds
$210-L_i$, the first two diversity intervals and their
outlier bounds. Minimize $\sum M_u l_u$ with
$0\le l_u\le2$ and $l_u+\sum_i z_{iu}\ge d_u$. The actual
orbit averages of the losses are feasible. If the verified
lower bound exceeds $B$, discard the group pair at this
placement. Otherwise bisect the larger group and check both
parts. When both are singletons use the next test.

## Joint membership

At orbit $u$ use the eight frequencies $z_{u,J}\in[0,1]$
of **exactly** the membership pattern $J\subseteq\{1,2,3\}$.
They sum to one. Use their marginals for all the same
constraints and require exact class sizes. The objective now
counts the actual loss of each pattern
$$
       \sum_{u,J} M_u z_{u,J}(d_u-|J|)_+.
$$
Add the intersection constraints for every $i<j$
$$
 \sum_u M_u\sum_{J\supseteq\{i,j\}}z_{u,J}
 \ \ge\ 420-L_i-L_j-U(L_i+L_j).
$$
The two-family bound applies independently of the placement.
These constraints must all hold for the **same** frequencies.

The averaged degree of a point in cell $j$ in class $i$ is
$\sum_u (M_u u_j/c_j)z_{iu}$. The coefficient is an integer
by counting sites through one specified point. Each degree
is at least $84-L_i$ by complementary pairs. In each of the
first two classes its designated center is in a singleton cell,
so its degree bounds every averaged degree from above. This
completes the constraints. They hold for the orbit averages
of every actual placement.

## Checking the lower bounds

In either test write the system as $Ax\le b$, $0\le x\le u$,
with objective $c^\top x$. Include an extra variable in
$[0,1000]$ with coefficient $-1$ in every row and cost 10,000.
Every original feasible point extends with this variable
zero. This lets the numerical solver return multipliers even
when the original constraints are infeasible.

For **any** nonpositive integer vector $y$ and $s=10^6$,
$$
 s c^\top x\ \ge\
 y^\top b+\sum_j u_j\min(0,sc_j-(A^\top y)_j).
$$
This follows by multiplying the inequalities by $y$ and using
the variable bounds on the residual terms. The verifier takes
rounded multipliers from SciPy, clips them to be nonpositive
and computes this right side directly from the integer entries
with Python integers. A branch closes only if the right side is
strictly greater than $sB$, or all its children close.

Run the following here with assertions enabled. The full check
used SciPy 1.17.0 with NumPy 2.3.5. The last argument is a
worker count, which defaults to one.

```sh
leancap-run python3 -B opposite_shifts.py
leancap-run python3 -B losses_eleven.py
leancap-run python3 -B eleven_structure.py
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 leancap-run python3 -B eleven_orbits.py 3
```

The first verifies the entire table imported by the last.
The middle two verify the [structural reduction](Eleven-Structure.md#forced-pairs-at-the-two-smallest-charges).
The last checks all 174 charge triples. The replay used
17,869 marginal tests and eight joint tests. The joint tests
occurred at $(14,21,21)$, $(14,21,22)$ and $(15,21,21)$.
All lower bounds needed for exclusion passed. This proves
(1) and hence the theorem.
