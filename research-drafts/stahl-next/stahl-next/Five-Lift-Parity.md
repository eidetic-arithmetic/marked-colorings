# The last pair obstruction and order sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Stahl's formula holds on sixteen points at rank five. For every
$q\ge1$, $0\le r\le4$, and arbitrary nonnegative integral point
weights $e$ of sum $W$, the price on five-sets with demand
$5q-r+e(S)$ at $S$ is
$$
                            16q-2r+W.
$$

Indeed only [five unit marks at base one](Distinct-Leaf-Centers.md#result)
could give a minimum-mass first failure here. Take maximal classes.
The [exterior conflict bound](Exterior-Spectrum.md#theorem)
forces at least fifteen deficient four-sets $X$ with no
five-extension choice. At most five consist entirely of marks.
Choose one with **an unmarked point**. We will exclude its
[eleven-point profile](Five-Lift.md#theorem). This step uses
neither the number of large classes at the profile nor a comparison
of different profiles.

Use the [smaller orders and the residue reduction](five.md#theorems)
and the [minimal saving](heavy.md#theorem). Once the uniform
formula holds, complete all point weights to their maximum by adding
stars to get the weighted lower bound. The reverse inequality uses
the ordinary construction and the indicated extra stars.

## Keeping the ordered lists

Use the [signed-face construction](Five-Lift-Faces.md#theorem).
Write the three rows as $R_1,R_2,R_3$, where only the first two meet,
at $d$. Use the same letters for their three names in $K$. Call a
point private if it belongs to a single row. Prescribe
$$
                          H_0=\{R_1,R_2\}.
$$
The first column is an unmarked point of $X$. At each active pair
$F$ let $L(F)$ be the two names of $K$ left over by its site using
the other three columns. Fix all choices through the $\beta$ step.
At a $\gamma$ source of size five both sides have size at least two.
Record the **ordered** lists $(H,J)$ of its positive and negative
sides. Thus all pairs on the positive side have list $H$ and all
pairs on the negative side have list $J$. These lists differ and
neither is $H_0$.

Choose independently, for each unordered pair of distinct lists,
which one wins. This is a tournament and need not be transitive.
Point $\gamma$ to the winner. The construction gives a symmetric
error $e_{xy}$, indexed by ordered pairs of distinct private
points of the same row. Its sum over **unordered** pairs is odd.

We separate the contribution to this error for each ordered choice
$(H,J)$. Take the coefficient of the facet with positive $\gamma$
and fixed signs on the four ordinary names and $\alpha,\beta$.
Additionally prescribe signs for the two other rows when reading
an error at $(\{x\},\{y\})$. There are bits $b_{xy}(H,J)$ such that
$$
                   e_{xy}=\sum_{H\ \mathrm{beats}\ J} b_{xy}(H,J),
                 \qquad b_{xy}(H,J)=b_{yx}(J,H).               \tag{1}
$$
All sums in the argument are modulo two. Crucially, for a **fixed
ordered choice**, the bit can be read with *any* signs on the two
other rows.

Here are details of this separation. Remove the seven specified
vertices (ordinary, $\alpha,\beta,\gamma$) from terms containing
all seven, discarding all other terms. In the boundary formula
this commutes with taking boundary on the remaining row symbols,
using the empty face and augmented chains. At size five we start
with a bit on the empty face at each $\gamma$ source. It is the
coefficient in the incoming cycle on the six symbols other than
$\gamma$ before coning. This cycle has top dimension in the
six-symbol sphere, so its coefficient is independent of the six
signs. The bit occurs for positive $\gamma$ precisely when it is
one and $H$ beats $J$.

Separate these starting bits by $(H,J)$ before choosing the winner.
At every clear face of size four their sum is zero **separately**.
Indeed all contributing sources there have the same ordered lists,
by the two-pair and triple-singleton comparisons. The incoming
chain there vanishes. If $\gamma$ is present its single sign
gives a cone of dimension at most six, with no nonzero six-cycle.
Without $\gamma$ there are at most six symbols. For the ordered
choice in question take a tournament where the positive list wins. At every
nonclear face of size four or three, use the very same row cone as
in the original filling, independent of the comparison. A clear
face of size three needs no projected chain, since it permits no
row signs. Thus we now have the boundary rule on each summand,
with vertices at size four and edges at size three. This follows
also directly by coning the projected boundary, since removing
the seven vertices commutes with a cone on a row.

At the private pair the resulting sum of edges is therefore a
cycle. It lies on the signed complex of the two other rows,
a square. It is zero or the full square. This proves independence
of both row signs. Reversing all signs interchanges $H,J$ and
$x,y$ in this calculation, since the starting coefficients are
unchanged by reversing the six earlier signs. This proves (1).

## Two rows vanish

Fix $x,y$ private to $R_1$ and let $z$ be its third private
point. Read the edge with **both row signs positive** in the
square for $(H,J)$. A size-three enlargement carrying this
edge must have sides
$$
                         (\{x\},\{y,z\}).
$$
Indeed to add a positive point it would have to lie in both
$R_2$ and $R_3$, which are disjoint. A negative point must
avoid both. Thus $b_{xy}(H,J)\ne0$ requires $J=L(yz)$ since
a contributing source extends that negative pair. Reading both
signs negative gives $H=L(xz)$.

Consequently at most one ordered choice can contribute to this
entry. Yet the sum over *all* ordered choices equals
$e_{xy}+e_{yx}=0$ by (1). All contributions vanish. The argument
applies to $R_2$ as well.

## Two exceptional pairs in the third row

Write $C=R_3$. For $i=1,2$ the members of the $i$th row family
on $Y$ are $R_i+t$ for at least two distinct tips $t$, since
their intersection is exactly $R_i$. Mark a pair in $C$ exceptional
if it is the full set of tips of one of these two rows. There
are at most two exceptional pairs.

If an active $F\subset C$ of size two is not exceptional, a site
with this pair and the three points of $X$ other than the first
cannot use either of the first two row names. For each name some
tip outside $F$ gives a disjoint member. The site uses $1+h$ of
the $3+h$ names of $K$ after trimming. Thus $L(F)=H_0$. In
particular **a pair in $C$ occurring on one side of a $\gamma$
source must be exceptional**.

## Twelve directed entries

For $x,y\in C$ distinct, let $E_{xy}$ have a one in that entry
and zeros elsewhere. Record $L(xd)$ for the four $x$ and $L(yz)$
for each exceptional pair. For inactive pairs allow arbitrary lists,
since a contributing source would force activity.

For distinct lists $H,J$, let $V(H,J)$ be the binary linear span
of the following arrays.

* Include $E_{xy}$ for each $y\ne x$ when $L(xd)=H$.
* For each exceptional pair $yz$ with $L(yz)=J$, include
  $E_{xy}+E_{xz}$ for each $x$ outside that pair in $C$.

Indeed, reading both row signs positive, the only size-three
enlargements of a private pair $(x,y)$ that can contribute are
$(\{x,d\},\{y\})$ and $(\{x\},\{y,z\})$ with $z\in C$.
The latter contributes the **same** bit to $(x,y)$ and $(x,z)$,
because the identical chain occurs in both boundaries. With
$b(H,J)$ the twelve directed entries we therefore have
$$
              b(H,J)\in V(H,J)\cap V(J,H)^{\mathsf T}.        \tag{2}
$$
The second inclusion follows by sign reversal.

One more constraint is essential. **Each $b(H,J)$ has even total
weight.** Flip just the comparison of $H,J$ in the tournament.
By (1) the symmetric error changes by
$b(H,J)+b(H,J)^{\mathsf T}$. The sum above the diagonal of
the change is zero since both tournaments give odd parity.
This is exactly the total of the directed entries. The other
two rows contribute nothing by the preceding argument.

## Finite conclusion

Use a tournament ordering the recorded lists by first appearance,
with the exceptional pairs first, then $xd$ in point order, then
all unrecorded lists. For each comparison in this order take the
even vectors in (2). Span all these spaces together. The resulting
space contains $e$ by (1). The [twelve-bit calculation](five_lift_parity.py)
shows that **every symmetric vector in it has even sum above the
diagonal**, contradicting the parity of $e$.

Run `python3 -B five_lift_parity.py`. It suffices to partition
the recorded positions by equality of lists. Assign each new
position to a previous block or begin a new block. Two unrecorded
lists give zero in (2). All unrecorded lists against one recorded
list give the same space, so use a single empty block for them.
The code uses all twelve directed bits, taking spans by adjoining
the translate of the current set by each new generator. It takes
intersections, transposes and tests parity directly.

| Exceptional pairs | Choices of pairs and partitions | Largest final space, in vectors |
|---:|---:|---:|
| 0 | 15 | 8 |
| 1 | 312 | 8 |
| 2 | 3,045 | 32 |

This completes the exclusion and proves the theorem.
