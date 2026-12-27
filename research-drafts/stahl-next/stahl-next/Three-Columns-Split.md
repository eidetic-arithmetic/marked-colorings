# Choosing only part of an anchor and leaving some points uncovered

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Variable anchors

Use the [three-column anchor theorem](Three-Columns-Anchors.md#a-criterion-with-varying-ranks).
There is no need to insist that all points of an anchor be
required in its sites. At each deep face $\theta=(A,B)$ choose
subsets $A_0(\theta)\subseteq A$, $B_0(\theta)\subseteq B$,
monotone under inclusion of faces and interchanged by reversal.
In the anchored lists require only these subsets, still avoiding
the full opposite side. The criterion and the
[two-cover improvement](Anchor-Covers.md#a-weaker-hypothesis-for-changing-anchors)
hold with the modified lists and the corresponding cores on
the free points.

Indeed on a coface of $\theta$ use the same two fixed requirements
for the lists at this anchor. The lists still shrink on increasing
the anchor and on enlarging the face. In the product triangulation
the required sites exist, and the comparison and omissions use
only the opposite-side deletion bounds and these inclusions.
At the insertion step the singleton subscript now has precisely
the modified lists. In the two-cover proof a point in a core
still removes the name of that core from the relevant sign.
The nonsmall flag argument there applies using witnesses through
the two required subsets. Numerical bounds derived by counting
deletions from full anchors need to be checked afresh if the
requirements change.

At an equal pair of lists $C$ of size $d+1$, let $t_x^+,t_x^-$
be the numbers of positive and negative cores containing the
free point $x$. The two-cover hypothesis holds if
$$
 \sum_x \big(q^{t_x^+}+(1-q)^{t_x^-}\big)<1
                         \quad\text{for some }0<q<1.
$$
Indeed assign names independently to the negative cover with
probability $q$ and to the positive cover otherwise. Apply
the union bound. In particular it suffices that the two degrees
at every point exceed $\log_2(2d)$.

## Allowing exceptions to both covers

Fix an exceptional face $\sigma=(A,B)$ with deficits $a,b\ge3$
and common list $C$ of size $d+1$, where $d=p+a+b$. At an
enlargement by free points $X$ positive and $Y$ negative, the
permissions for the single subscript $[\sigma]$ are
$$
                +(C\setminus T(Y)),\qquad -(C\setminus S(X)).
$$
Thus $S(X)$ is the set of names whose **negative** witnesses
all meet $X$, and $T(Y)$ uses positive witnesses and $Y$.
For example $S(\{x\})$ consists of the names whose negative
cores contain $x$.

Partition $C=P\sqcup Q\sqcup J$. Call a positive set $X$
admissible if $Q\cap S(X)=\varnothing$, and a negative set
$Y$ admissible if $P\cap T(Y)=\varnothing$. We can now
allow nonempty admissible sets on **both sides**. The following
conditions together suffice for the single-anchor filling.

1. Admissible sets have sizes at most $a-2$ on the positive
   side and $b-2$ on the negative side.
2. For disjoint admissible $X,Y$ not both empty,
   $$ J\cap S(X)\ne J\cap T(Y). $$

Indeed both conditions imply the
[dual test](Three-Columns-Dual.md#a-test-on-common-losses).
The first gives exactly the required loss at the two thresholds,
and any simultaneous allocation forbidden there would make
both sets admissible and both intersections in 2 equal.

For example, for a set $D$ of at most $\min(a,b)-2$ exceptions
it suffices to have the two disjoint core covers off $D$ and
for each $x\in D$ a name in $J$ with $x$ in both cores and a
witness on each side avoiding $D-x$. Indeed admissible sets
are then contained in $D$, and an element of either member
of a disjoint nonempty pair gives the inequality in 2.
