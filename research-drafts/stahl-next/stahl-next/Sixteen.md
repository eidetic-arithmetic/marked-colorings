# All folds on sixteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

This is a second proof of [the order-sixteen result](Five-Lift-Parity.md#theorem).
It uses the degree of a filling on two facets. Keeping actual tips
in the row permissions lets us finish by cancellation of two paths
for each ordered comparison, without enumerating lists.

## Theorem

For every positive integer $q$ and $0\le r\le4$,
$$
                  \chi_{5q-r}(KG(16,5))=16q-2r .
$$
Adding nonnegative integer weights to the points and increasing
the demand on each five-set by the sum of its weights increases
the price by exactly the total weight. In particular
$\chi_6(KG(16,5))=24$ and the price at demand $1+e(S)$
is $8+W$ where $W$ is the total weight.

By the [first-failure reduction](five.md#normalization-and-capacities)
and [all folds at fifteen](unpaid-fifteen.md#theorem), it suffices
to rule out a minimum-mass first failure at sixteen. It has
[five or six units](Lower-Seven.md#theorem) and
[six are impossible](Distinct-Leaf-Centers.md#result). Use the
maximal intersecting families of the reduction, twelve in all.
By the [exterior spectrum](Exterior-Spectrum.md#theorem) at least
fifteen distinct deficient four-sets $X$ have no five-extension
choice. Only five four-sets consist of marks alone. Thus we can
and do take $X$ with an **unmarked** point, called column $1$.

We exclude the forced [eleven-point profile](Five-Lift.md#theorem)
for this $X$. The weighted conclusion then follows by completing
the weights to their maximum $m$ with stars and applying the
uniform formula with $q+m$. Adding stars to a uniform coloring
gives the reverse bound.

## Use the actual row extensions

Use [the signed construction](Eleven-Parity.md#signed-cells-and-the-two-facets)
with two refinements. Denote the two rows meeting at $d$ by
$R_1,R_2$, the third by $R_3$, and their names in $\mathcal K$
by $k_1,k_2,k_3$. Call $u$ outside $R_i$ a tip of that row
if $R_i+u$ actually receives $k_i$.

* For a row permission toward $A$ still require that $B$ miss
  the row. Require that $A$ be inside the row or have just
  one outside point, a tip. This is inherited by subfaces.
* For **every** four-set $B$ missing $d$, choose $h(B)$ from
  the ordinary palette of $B+d$. Even with a row there,
  at least one ordinary name is necessary. The singleton supply
  is at most $e(B+d)-1$, the demand is $1+e(B+d)$, and at
  most one row can occur.

In the labeling rule count a site as admissible whenever it
receives no row name. A six-set still contains an admissible
five-set, keeping $d$ if present. If the selected side is itself
a five-set receiving a row name, use that row. No row label
can conflict on a flag. At a clear four-set pair all six sites
obtained by adding one of the three unused points to either side
are admissible. So are both extensions by $v$. For the latter,
a row using $v$ as tip would equal the entire four-set on its
side. Hence the [degree calculation](Eleven-Parity.md#reading-a-critical-pair)
and the compulsory singleton counts apply as written.

Now **every** subtrace of size two through four on either side
of a critical pair is active. The only previous restriction on
a shorter trace was when it dropped $d$ from a side $A$.
In equation (1) of the degree calculation, $h(B)$ is now an
actual ordinary name of $B+d$ even at a row site. This supplies
the missing disjoint witness. The [singleton theorem](Five-Lift-Witness.md#theorem)
already excludes all help away from the centers at these shorter traces.

The [comparison rules](Eleven-Parity.md#comparing-columns-and-triples)
and [odd count](Eleven-Parity.md#the-last-pairs) remain valid.
A row can have both signs only at sizes at most two, and a
singleton still has its own row in just one sign. At an
obstructed pair $(x,y)$ in one private group, **both points are
tips of both other rows**, since both signs of each other row
are necessary.

## A row name forced into a first-column union

The first column has weight zero. Write $P_1(T)$ for the union
of first columns of active four-sets avoiding $T$. At any active
pair $F$ this union lies inside the two names left in $\mathcal K$
after removing the retained names of $F\cup(X-1)$. Thus if
$|P_1(F)|=2$, **any row name with an actual site on $Y$ disjoint
from $F$ belongs to $P_1(F)$**. It was excluded from that
retained palette by disjointness. In particular, if $x$ is a
tip of row $i$ and $F$ avoids $R_i+x$, then $k_i\in P_1(F)$.

At a rich triple $D$ supporting both $\alpha$ signs, every pair
$F\subset D$ is active by the strengthened trace statement.
Consequently $P_1(F)=P_1(D)$ by size and inclusion. Order the
two-element sets used for $\beta$ with
$$
                         \{k_1,k_2\}\quad\text{first}.
$$
Keep the convention that $\beta$ points toward the **greater**
set when both triples are rich.

## Separate each ordered comparison

Work over $\mathbb F_2$. Always fill by a row cone when a row
is permitted in just one sign, giving priority to $R_1$, then
$R_2$, then $R_3$. At clear size six with both $\alpha$ signs
and two triples use the cone on $\beta$. At clear size five
with both $\beta$ signs use the cone on $\gamma$.
Fix a facet $L$ on the seven nonrow symbols with **negative**
$\beta$ and **positive** $\gamma$. The signs of $\alpha$ and
the four ordinary names can be arbitrary.

In chains from size five down, keep the terms containing $L$
and erase $L$ from these terms. Use augmented row chains,
so at size five this gives just a coefficient at the empty
face. At lower sizes the boundary rule still holds, since
a boundary term containing $L$ comes only from deleting a row.
Row cones commute with this operation.

At size five the coefficient can be nonzero only at a clear
positive triple $D$ and negative pair $F$. Indeed a nonclear
face was filled with a row, and $\gamma$ must point to the
triple. For such a coefficient we have
$$
                   H=P_1(D)<G=P_1(F),\qquad |H|=|G|=2 .
$$
At a clear pair of triples $(D,E)$ with both $\alpha$ signs
write $q(D,E)$ for the bit saying the incoming chain is the full
sphere on the ordinary names and $\alpha$. Put $q=0$ at other
pairs of triples. For the fixed ordered comparison $H<G$ the
size-five coefficient is
$$
       c_{HG}(D,F)=
       1_{\{P_1(D)=H\}}
       \sum_{\substack{E\supset F,\ |E|=3\\P_1(E)=G}}q(D,E).
                                                               \tag{1}
$$
Use this formula at clear faces of the indicated sizes with
$F$ active, taking zero elsewhere. To see it, the cone on
$\gamma$ takes its coefficient from the facet with negative
$\beta$. Only a triple extending $F$ and rich with the greater
set can supply this sign. Conversely such a term forces
$P_1(F)=G$. If there is only this one sign of $\beta$, the
sum is zero anyway. The incoming five-cycle then lies on the
four ordinary names, $\alpha$ and at most one sign of $\beta$,
so is zero. If $\beta$ occurs in both signs the cone gives (1).

Each $c_{HG}$ can be propagated **separately**. At a clear
size-four face the size-five coefficients have sum zero, since
no chain of dimension seven exists on the seven nonrow symbols.
At two pairs the labels $H,G$ are determined by those pairs
whenever a term is present. At a positive triple and negative
singleton each $q(D,E)$ in (1) contributes twice, once for each
pair of $E$ containing the singleton. Both pairs are active and
both faces clear. These checks exhaust the possible deletions.
Thus the sum vanishes separately for each $H,G$.

At nonclear sizes four and three propagate each part by the fixed
row cones. At clear size three there are no row terms and no
nonzero incoming row chains. This gives precisely the projection
of the original construction on summing the parts. At size two
each part of the incoming chain is now a cycle on the permitted
row symbols by two-step cancellation. In particular at $(x,y)$
private to one row the only possible nonzero part is the entire
signed square on the other two rows. This forces all four signed
edges with coefficient one, and requires both $x,y$ to be tips
of both other rows. An original obstruction must have at least
one such nonzero part, by the choice of $L$.

## The three private points in a row through the double

Fix $H<G$ and private points $x,y,z$ in one row through $d$.
At $(x,y)$ read the edge with both other row signs positive.
The only contribution can come from $(x,yz)$ since these two
other rows are disjoint. So the coefficient is the same at
$(x,z)$. Likewise reading both signs negative gives equality
at $(x,y)$ and $(z,y)$. This uses the full square or zero at
each ordered pair and works even if some of the points are
missing tips. It follows that all six ordered pairs have the
same bit for this fixed $H,G$.

If it is one, $(x,yz)$ has a source $(D,F)$ of (1) with
$F=yz$, giving $P_1(yz)=G$. But at $(y,x)$ the negative edge
uses $(yz,x)$. Its source has $yz\subset D$, giving
$P_1(yz)=H$ by the active pair bound. This contradicts $H<G$.

## The four private points in the third row

Suppose the part $H<G$ is nonzero at $(x,y)$ in $R_3$. Thus
$x,y$ are tips of $R_1,R_2$. The greater set $G$ cannot be
$\{k_1,k_2\}$ by the chosen order. Fix $i\in\{1,2\}$ with
$k_i\notin G$.

Consider a term $q(D,E)$ contributing from (1) above $(x,y)$.
Thus $D$ contains $x$ and $E=yct$ contains $y$. Both $yc$
and $yt$ are active with first-column union $G$. The actual
site $R_i+x$ implies
$$
                            c,t\in R_i.                         \tag{2}
$$
Indeed either pair missing $R_i$ would also miss $x$ and
would force $k_i$ into its union.

Read the coefficient of the edge $+R_1,+R_2$ of the square
at $(x,y)$. Its possible immediate sources are
$$
                  (x,yz)\quad (z\in R_3-\{x,y\}),\qquad (xd,y).
$$
The first ones contribute nothing by (2), since the negative
pair in (1) would have to be $yz$. In the last source, $d\in D$,
so **both $c,t$ are private points of the same row $R_i$**.

For clarity, keep $D=xda$ and $E=yct$ fixed. Check the coefficient
of $q(D,E)$ through $(xd,y)$. For the choice of negative pair
$yc$ in (1), the two intervening faces of size four are
$$
                            (xda,y),\qquad(xd,yc).
$$
At $(xd,y)$ the cone is on $+R_1$. Thus we read the coefficient
at $+R_2$ from these two faces. Each nonclear size-four face
passes the coefficient exactly when its preferred row cone
is on $+R_2$. A clear face passes zero.

Replacing $c$ by $t$ preserves **all** these tests. Indeed the
two points lie in the same private group. At every face above
$(x,y)$ neither sign of $R_3$ is available. Toward the positive
side the only possible tip of $R_1$ or $R_2$ is $x$, already
present, and toward the negative side it is $y$. Thus for these
two rows all permissions depend only on the row memberships
of the additional points. In particular $(D,yc)$ and $(D,yt)$
are clear together, and both pairs are active. The term
$q(D,E)$ therefore contributes twice with the same coefficient,
giving zero.

This makes the positive edge coefficient zero, contrary to the
full square. All possible pairs have been excluded, contradicting
[the odd count](Eleven-Parity.md#the-last-pairs) and proving
the theorem.

## Optional check of the two paths

Run `python3 -B sixteen_row_cones.py`. The [check](sixteen_row_cones.py)
enumerates the 6,408 ordered choices of $x,y,D,E$ in the last
row calculation with $(D,E)$ clear. It counts the six possible
orders for adding three signed points from $(x,y)$ up to each
$(D,F)$. Each path needs a clear endpoint and two cone apices
giving the positive edge. Before (2) there are 2,520 odd
coefficients. Of the 1,368 choices passing (2), 144 have at
least one path, and every coefficient is even.
