# Using just the cubic coefficients on one matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## An exterior product that forces one change

Take an antipodal binary coloring of the $m$-sets of $2m$ points.
Suppose on **one** matching cube its polynomial over $\mathbb F_2$
has degree at most three. Write $T$ for the set of triples with
nonzero cubic coefficient in the multilinear polynomial. We give a
sufficient condition on $T$ alone. It is independent of all lower
coefficients and all colors away from that cube.

Order the pairs $1,\ldots,m$, where $m\ge2$. Use the exterior
algebra over $\mathbb F_2$ on
$$
                     u_i,v_i\qquad(2\le i\le m-1),
$$
so generators commute and have square zero. Set $u_1,v_1,u_m,v_m$
to zero. Form the linear forms and two-forms
$$
 t_{ij}=
 \begin{cases}
        u_j+u_i+v_i & j<i,\\
        v_j         & j>i,
 \end{cases}
 \qquad
 H_i=\sum_{\{i,j,k\}\in T}t_{ij}t_{ik},
$$
counting each unordered triple once for fixed $i$.

**Theorem.** If for some ordering and some $m-2$ indices $I$
one has
$$
                          \prod_{i\in I} H_i\ne0,                \tag{1}
$$
there is a one-change geodesic on that cube. In fact the sole
change is on one of the two indices outside $I$.

To see this, use $u_i,v_i$ as ordinary binary variables for the
moment. Start the transversal at the choices $u_i$. Build the
order of flips by processing indices in order, inserting each
at the beginning if $u_i+v_i=1$ and at the end otherwise.
Just before flipping $i$, any $j>i$ has value $v_j$. Any $j<i$
has value $u_j+1+u_i+v_i$. The change indicator $c_i$ is the first
difference in direction $i$ at these choices. Thus $c_i$ has degree
at most two in the binary variables, and its part of degree two
is $H_i$. Here the exterior product discards squares because
repeated binary variables lower the degree upon multilinearization.

The indicator $\prod_{i\in I}(1+c_i)$ that these flips all
preserve color has top coefficient (1) on all $2m-4$ variables.
This is the parity of its number of satisfying assignments.
Indeed every proper monomial has even sum over the assignments.
At a satisfying assignment at most two flips can change color,
and the two ends have opposite colors, proving the theorem.

## Attaching arbitrarily many blocks

For a four-set $F$ let $\partial F$ denote the four triples
inside it. Sums of triple systems below are symmetric differences.
Antipodality requires that each pair occur in an even number of
triples, by the quadratic coefficients of $h(z)+h(z+\mathbf1)$.
Each $\partial F$ has that property. These examples can be realized
on a cube by summing
$(z_a+z_d)(z_b+z_d)(z_c+z_d)$ for $F=\{a,b,c,d\}$ and adding
one coordinate to make the coloring antipodal.

**Attachment rule.** Start from any instance passing (1). Take
two old indices $p<q$ and insert a new block $J$ between them.
Choose any graph $G$ on $J$ whose adjacency matrix is nonsingular
over $\mathbb F_2$. Add to the old triple system
$$
                  \sum_{ij\in E(G)}\partial\{p,q,i,j\}.
$$
Then (1) holds with all new indices adjoined to $I$. In particular
one may repeatedly attach two new indices along any two old ones.

For the proof keep the old order and the same outside indices
with generators set to zero. For a new $i$, each neighbor $j$
contributes the sum of the three pair products among
$t_{ip},t_{iq},t_{ij}$. In the exterior algebra this is
$(t_{ip}+t_{iq})(t_{ij}+t_{iq})$. Consequently the new forms are
$$
 H_i=(u_i+v_i+u_p+v_q)
       \sum_{j\in J}G_{ij}(t_{ij}+v_q).
$$
Make the invertible change of generators
$U_i=u_i+u_p$, $V_i=v_i+v_q$ on $J$. Each first factor becomes
$U_i+V_i$. Modulo the span of these first factors the second
factors are $\sum_jG_{ij}U_j$. Thus all $2|J|$ factors are
independent and their product is the product of all the $U_i,V_i$.
In any remaining factor we can now set all these new generators
to zero. This restores the old forms. Indeed the new contributions
to $H_p$ vanish because $v_i=v_j=v_q$, and those to $H_q$
vanish because $u_i=u_j=u_p$. This proves the rule.

For even $m$ start with two indices, the empty triple system and
the empty product. For every odd $m\ge7$ one can start with seven
indices in the displayed order and
$$
           T=\partial1234+\partial1245+\partial1346+\partial1567,
              \qquad I=\{1,2,4,5,6\}.
$$
Multiplying these five $H_i$ in order leaves respectively
$6,6,15,5,1$ nonzero monomials. Here is a direct replay over
sets of monomials.

~~~python
from itertools import combinations

T = set()
for F in ((1,2,3,4), (1,2,4,5), (1,3,4,6), (1,5,6,7)):
    T ^= set(combinations(F, 3))

def t(i, j):
    terms = {(j,0), (i,0), (i,1)} if j < i else {(j,1)}
    return {a for a in terms if a[0] not in {1,7}}

P = {frozenset()}
for i, count in zip((1,2,4,5,6), (6,6,15,5,1)):
    Q = set()
    for F in T:
        if i not in F:
            continue
        j, k = sorted(set(F) - {i})
        for a in t(i, j):
            for b in t(i, k):
                for M in P:
                    if a != b and a not in M and b not in M:
                        Q ^= {M | {a,b}}
    P = Q
    assert len(P) == count
~~~

The condition is sufficient. The entirely quadratic case, which
has $T$ empty, instead admits the
[interaction graph test](Mixed-Diagonals.md#a-reduction-to-diagonals-without-antipodality).

## Three linear factors on the whole layer

The [full three-factor result](Plane-Components.md#the-theorem)
uses the odd-support reduction here. There are two direct extensions of the
[two-factor result](Two-Linear-Factors.md#results) that do not need
the exterior product. Suppose the antipodal coloring on the
$m$-sets of $2m$ points is given by
$$
                     Q_0+L_1Q_1+L_2Q_2+L_3Q_3,
$$
with affine $L_i$ and quadratic $Q_i$. There is a one-change
geodesic if either of the following holds.

* Some $L_i$ has an odd number of nonzero linear coefficients.
* Each of the eight possible triples of linear coefficients
  occurs on an even number of points.

For the first assertion change the basis of the three factors
so $L_3$ has odd support and the others have even support, adding
$L_3$ to any other odd factor and adjusting $Q_3$ accordingly.
Put $K=Q_0+L_1Q_1+L_2Q_2$ and $\Delta F(X)=F(X)+F(X^c)$.
On $L_3=0$ we have $h=K$, so antipodality determines $h$ on the
other half as well and gives
$$
        h=K+L_3(1+\Delta K),\qquad
        \Delta K=\Delta Q_0+L_1\Delta Q_1+L_2\Delta Q_2.
$$
Each $\Delta Q_i$ is affine. Regrouping gives a quadratic plus
two products of an affine and a quadratic, as required.

For the second assertion use the nonempty classes of coefficient
triples as blocks, taking half of each. On this product the
coloring is quadratic because every $L_i$ is constant. By
[charging to distinct blocks](Quadratic-Sections.md#charging-components-to-distinct-blocks)
some matching has at most eight components requiring a change.
Antipodality makes this number odd, hence at most seven.
[Joining the changes](Mixed-Diagonals.md#seven-directions) gives
the result. This last argument applies whenever the coloring is
quadratic on just the balanced section of eight even blocks.
