# Balanced inequalities beyond intervals

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Interval cone](Signed-Intervals-Cone.md#the-cone-identity) · [Omitting a point](Paired-Crossings.md#only-one-side-of-the-cut-is-needed) · [Lifting the rank](Vertex-Exchange.md#lifting-several-ranks)

In every rank $k\ge2$ some **optimal** balanced weightings on $2k+2$ points cannot be expressed as signed mixtures of circular partitions. This is true even if the partitions may use arbitrary orders and arbitrarily oriented sets before cancellation. The obstruction is visible at just two middle sets. It distinguishes the certificates available on general sets from those on one cyclic order. It does not show a failure of the one-change conjecture, which asks for the existence of a good order.

## A cone without a prescribed order

Assign a signed number $c_A=-c_{N\setminus A}$ to each nonempty proper subset of $N$. For a collection of rows write $c_A$ for the mass at $A$ less that at its complement. We may cancel complementary pairs of equal mass without changing either the defect or the difference between the common point load and the load of a maximal intersecting family. A [circular partition](Balanced-Row-Graphs.md#defect-one-is-a-circular-partition) into $2p+1$ nonempty blocks gives the signed sum of the $2p+1$ windows of $p$ successive blocks, each with mass one. Its defect is one.

Omit a reference point $x$ and put $M=N-x$. Use coordinates $c_A$ for nonempty $A\subseteq M$. The exact cone for balanced weights is
$$
 \sum_{A\ni i} c_A=0\quad(i\in M),\qquad
 \sum_A c_A f(A)\le0\quad(f\text{ increasing and intersecting on }M).
                                                                    \tag{1}
$$
Its defect functional is $d=\sum_A c_A$. Indeed the left sides of (1) are the excesses of the corresponding point star or maximal intersecting family over the star at $x$, using the [self-dual extension](Paired-Crossings.md#integral-realization-and-all-the-slack). Conversely take the positive mass on each oriented set and use the same equations. For nonzero $c$ this gives a balanced weighting, of positive defect by [strict expansion](Balanced-Row-Graphs.md#removing-all-inessential-edges) and rational polyhedrality. For the real case one can restrict to the orthant of $c$ and take conic combinations of its rational generators.

The polar formulation has a direct meaning. Given any function $b$ on the nonempty subsets of $M$, the inequality $\sum_A c_A b(A)\le Ld$ holds for all (1) exactly when
$$
    b(A)-L=\sum_{i\in A}\gamma_i+\sum_f z_f f(A),
                        \qquad z_f\ge0 .
$$
This is the finite Farkas lemma, with unrestricted $\gamma_i$. When $b$ vanishes on singletons, absorb point stars into the first sum. Every other $f$ vanishes on singletons, forcing $\gamma_i=-L$. The question becomes realization of
$$
                         L(|A|-1)+b(A)                             \tag{2}
$$
by nonnegative masses of increasing intersecting families, with equality at every nonempty subset of $M$.

For example **each coordinate satisfies $|c_A|\le d$**. For a positive bound choose $x$ outside $A$, set $L=1$ and $b$ equal to the indicator of the single set $A$. Order $M\setminus A$ before $A$. Give each point a name paid on sets containing it and some earlier point. This gives $|S|-1$ on every nonempty $S$. Extend the name of the first point of $A$ to all supersets of $A$. Only $A$ itself gains a use. This proves the upper bound directly by (1), including a singleton $A$ where the added name is a star. Use complementation for the lower bound.

## An obstruction in every rank

Two distinct intersecting windows of one circular partition omit **at least two** blocks between them, counting the blocks outside their union. Indeed the two $p$-windows use at most $2p-1$ blocks. Thus if $A,B$ meet and their union misses just one point, every nonnegative combination of signed circular partitions satisfies
$$
                               c_A+c_B\le d.                        \tag{3}
$$
The conclusion allows cancellation and arbitrary orders.

Here are balanced row graphs at $n=2k+2$ with $a=2k$, $d=2$, all labels of size $k$ or $k+1$, and two such middle sets with masses two and one. No two middle labels are complementary, so they may all be taken low in one cut. The ratio $a/d=k$ is [best possible](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question). Inequality (3) fails by one unit.

Start on six points numbered 0 to 5. Use the rows
$$
      03,\ 13,\ 04,\ 14,\ 24,\ 34,\qquad
      035,\ 125,\ 125,\ 025 .
$$
Every point occurs four times. The last four rows meet at 5. For the first six rows, the following table assigns distinct disjoint partners among the last four on every maximal intersecting sublist. Write $U,V$ for the two copies of $125$.

| Pairs | Partners in the displayed order |
|---|---|
| $03,04$ | $U,V$ |
| $13,14$ | $025,035$ |
| $03,13,34$ | $U,025,V$ |
| $04,14,24,34$ | $U,025,035,V$ |
| $03,04,34$ | $U,V,025$ |
| $13,14,34$ | $025,035,U$ |

These are the stars and triangles, with the star at 2 contained in the one at 4. Thus an intersecting selection has at most four rows in total. Take $A=125$ and $B=035$. Their union misses only 4.

Maintain two disjoint maximum columns, one containing the two copies of $A$ and the other containing $B$. Start with the columns of 2 and 3. To go up one rank add points $x,y$ to the rows of the first and second columns respectively. At each of the two uncovered rows $D$ use
$$
                     D+x,\qquad D+y,\qquad N\setminus D ,
$$
where $N$ is the **old** ground. This is the [one-exchange lift](Vertex-Exchange.md#lifting-several-ranks). The independence number increases by two and the defect stays two. The new columns of $x,y$ are disjoint and maximum. Replace $A,B$ by $A+x,B+y$. Their intersection and the single omitted point persist.

All row sizes increase to one of the two required sizes. Middle rows obtained by adjoining a new point come from old middle rows, hence meet each other. A new middle row of the form $N\setminus D$ comes from an old small row, so meets every old middle row, and two such complements meet since $|N|>2k$. This proves the simultaneous cut condition and completes the induction.

## What this excludes

On one fixed order every balanced weighting is a mixture after signed cancellation by the [grid theorem](Signed-Intervals-Cone.md#the-cone-identity). Even allowing mixtures over **all** orders does not generate the cone (1). In particular a proof that uses circular partitions as the only generators must explain why other balanced inequalities can be discarded for the specific objective of interest. Formula (2) gives the dual task of realizing additional demands by a common set of names.
