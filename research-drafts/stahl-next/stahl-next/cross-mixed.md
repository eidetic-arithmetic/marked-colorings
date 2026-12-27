# Four-sets meeting pairs or triples

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take a nonempty family $A$ of four-sets and a family $B$ of
$r$-sets on $N\ge 4+r$ points, with $r=2,3$. Every member of
$A$ meets every member of $B$. Suppose $B$ has empty total
intersection and at least $g$ members. Then $|A|+|B|$ has the
following sharp upper bounds $H_{r,g}(N)$.

| $r$ | $g=3$ | $g=4$ |
|---|---:|---:|
| 2 | $3\binom{N-3}2+N$ | $2\binom{N-2}2+3$ |
| 3 | $7\binom N2-25N+63$ | $6\binom{N-4}2+4(N-4)+5$ |

No condition on the intersection of $A$ is needed. For equality
take the indicated $B$ and all four-sets meeting it.

* For pairs use $12,13,23$, adding $14$ in the last column.
* For triples use $123,456,124$ in the first column and all
  triples on four points in the last.

In particular $H_{3,3}(N)=D_3(N)+3$ in the
[four-set notation](cross-four.md#theorem).

## A matching on a bounded ground

Select $g$ members $\mathcal S$ of $B$ with empty intersection.
Indeed a minimal witness has size at most $r+1$, since each row
misses a distinct point common to all the others. If $r=g=3$
and four rows are needed, they are all triples on four points.
Use those four rows and the $g=4$ bound, which is lower by
$\binom{N-5}2-1$. In the other cases pad the witness to $g$
with distinct rows. Choose one $X\in A$.

Put $t=\max(4+r,|X\cup\bigcup\mathcal S|)$. On a ground of
size $m\ge t$ containing these points consider two lists
$$
 \mathcal L_j(m)=\{a: |a|=4-j,\ a\text{ meets every row of }\mathcal S\},
 \qquad
 \mathcal R_j(m)=\{b: |b|=r-j,\ b\cap X\ne\varnothing\}.
$$
Any matching of disjoint pairs $a,b$ between the two lists
bounds the sum of cross-intersecting sublist sizes by the two
list sizes minus the matching size. The [integer check](cross_mixed.py)
constructs matchings giving the following bounds with $H=H_{r,g}$.

| Lists | Bound |
|---|---:|
| $j=0$, $m=t,t+1,t+2,t+3$ | $H(m)$ |
| $j=1$, $m=t$ | $H(t+1)-H(t)$ |
| $j=2$, $m=t$ | $H(t+2)-2H(t+1)+H(t)$ |

For $N<t+4$ the first line suffices. Otherwise fix $t$ points
as above. Each member of $A$ has at most two points outside,
since the rows of $\mathcal S$ have empty intersection. Each
member of $B$ also has at most two outside, since it meets $X$.

For $j=0,1,2$ take two disjoint outside $j$-sets $I,J$.
The traces of members of $A$ with outside part $I$ and those
of $B$ with outside part $J$ belong to the indicated lists at
$t$ and cross-intersect there. Average over ordered disjoint
choices. Each marginal is uniform, so the contribution from
the layer with $j$ outside points is at most
$\binom{N-t}j\Delta^jH(t)$. Summing gives $H(N)$ since $H$
is quadratic.

## Replay

Run `leancap-run python3 -B cross_mixed.py`. Add rows one at a
time, trying every intersection with the points already used
and consecutive labels for new points. Identify lists up to
permuting the rows and permuting points, by sorting the columns
of the incidence matrix for each row order. For $X$ keep the
row order fixed and again sort columns. The matching search
uses alternating paths. Only distinct endpoints, disjointness
and size of the final matching are required.

| $r,g$ | Lists with empty intersection | Placements of $X$ checked |
|---|---:|---:|
| 2,3 | 4 | 25 |
| 2,4 | 10 | 93 |
| 3,3 | 7 | 131 |
| 3,4 | 55 | 1,647 |

## Retaining the exception bound

Consider a maximal intersecting five-family whose transversal
pairs form a star of $t=1,2,3,4$ edges. Retain any $m$ points
including its center and leaves. Put $N=m-1-t$. Beyond the
$L_m(t)$ members through these pairs, the following are bounds
on the **retained** size. Exception counts refer to the original
family. An exception at a point means a member missing it.

| $t$ | Original exceptions | Additional members at most | Range |
|---|---|---:|---|
| 1 | At least three at each endpoint | $D_4(N)+3$ | $N\ge12$ |
| 2,3 | At least $g=3$ or $4$ at the center | $H_{5-t,g}(N)$ | $N\ge9-t$ |
| 4 | At least three at the center | $N$ | $N\ge5$ |

Thus when restricting to the ordinary points and the marked leaves
one can use these improvements to the
[retained capacity](retained-five.md#theorem) even if **all**
the exceptions were lost.

Indeed use the [two original lists](five.md#normalization-and-capacities)
$A,B$ of four-sets through the center after removing it and
$(5-t)$-sets in the exceptions after removing the leaves.
Here $A$ uses no leaf. The lists cross-intersect and $B$ has
empty intersection. Write $A_0,B_0$ for their restrictions to
the $N$ remaining points.

If $A_0$ is nonempty, project every row of $B$ onto the $N$
points and take **all** extensions to size $5-t$ there. This
new list contains $B_0$ and still cross-intersects $A_0$.
Its intersection is empty, since on more than $5-t$ points the
intersection of all extensions of a trace is just the trace.
The new list has at least the required $g$ members. If a row
lost even one point, its trace alone has at least $N-(5-t)+1$
extensions. Otherwise all original rows are still present.

At $t=2,3$ apply the theorem above. For empty $A_0$ at $t=3$
use $\binom N2\le H_{2,4}(N)$. At $t=2$ the original $A$ is
nonempty, since otherwise the two leaves give another transversal
pair. Hence $|B_0|\le\binom N3-\binom{N-4}3\le H_{3,4}(N)$.
At $t=4$ the projected singletons must all lie in each row of
$A_0$. For $j\ge3$ singletons the total is at most
$j+\binom{N-j}{4-j}\le N$, using zero for a negative lower index.
If $A_0$ is empty the bound is immediate.

At $t=1$ the original lists are symmetric with both intersections
empty. If either retained list has at most two members, project
that side and use the [list bound](cross-four.md#two-small-bounds)
on the other, or just count both small lists. If a retained list
of size at least three has empty intersection, project the opposite
side and use the [equal-rank sum](cross-four.md#theorem).
Otherwise both retained lists have common points. For each list
use an original opposite member missing its common point. The sum
is at most $2(\binom{N-1}3-\binom{N-5}3)\le D_4(N)+3$.

At $m=29$, for $t=1,2,3,4$ respectively the new allowances for
three exceptions are **3,148, 1,688, 718 and 24**. For four
exceptions at $t=2,3$ they are **1,479 and 509**.
