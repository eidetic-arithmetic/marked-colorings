# A local bound for three weighted columns at every rank

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge4$, $n\ge2k+2$. Put nonnegative integral weights of
total $W$ on three designated points and zero elsewhere.
Suppose $n-2k+1+W$ names supply one plus the weight on every
$k$-set, with disjoint palettes on disjoint sets. Choose one
name on every ordinary site, meaning a site avoiding all three
marks. In **every** ordering of the ordinary points
there are two disjoint interlacing $(k-4)$-sets $A,B$ such
that at least $n-2k+6$ distinct chosen names occur on sites
avoiding $A$ or avoiding $B$. Interlacing means that the
points alternate between $A$ and $B$ in the induced order.
For $k=4$ take two empty sets.

In particular the exact price $n-2k+2+W$ holds for $W\le4$
supported on at most three points. At smaller orders $2k,2k+1$
the usual complementary pair and incidence bounds apply.
This strengthens the [three-unit proof](Three-Units-All-Ranks.md#theorem)
by requiring one additional ordinary name.

## The comparison sign disappears

Use the [comparison and signed chains](Three-Units-All-Ranks.md#comparing-columns)
with $m=n-3$, $p=m-2k+2$, and the same alternating window.
In this proof there is **no global bound** on the chosen
ordinary names. Suppose in some order
$$
      |P(A)\cup P(B)|\le p+6                         \tag{1}
$$
for every interlacing pair as in the theorem.
At $|D|\ge k-3$ we retain the stronger bound $p+1$ by
adjoining the three marks.

For all faces in the window with at least one side of size
at least $k-3$, construct chains as before, preferring an
ordinary cone. In the simplicial construction always choose
the site on a given side as a function of that side alone.
All these steps use only the stronger bound.

We claim that **no term contains the comparison symbol**
at a face of dimension $p+3$ or greater. As before write
$a=k-1-|A|$, $b=k-1-|B|$, so $d=p+a+b$.
A nonzero comparison cone is possible only at a tight pair
$X,Y$. Indeed the ordinary lists must agree. For $a+b=1$
their common size is at most $p$, too small for a term of
size $p+2$ even with the symbol, and for $a+b\ge2$ the
bound $p+1$ suffices similarly.

At $a+b=3$ follow a term with the symbol through successive
ordinary cones to the tight pair where that symbol was added.
This is possible since the simplicial chains never use it.
The term at the tight pair uses every ordinary name in the
common list $C$ of size $p$. Thus the three ordinary cones
introduce three distinct names outside $C$.

If both sides have size at least $k-3$, each ordinary list
contains $C$ and has size at most $p+1$. Only two names in
total are available outside $C$. Otherwise, say $a=0,b=3$,
the full side $A=X$ has list $C$. The first enlargement
necessarily adds to $B$, bringing the other list down to at
most $p+1$. This leaves only one new name for the two
remaining cones. These contradictions prove the claim at
$a+b=3$. It follows at all greater dimensions already
constructed since ordinary cones cannot add the symbol.

## Dropping the last boundary

Write $d=p+6$. At an alternating face of size $2k-8$
the two sides have size $k-4$. Include the empty face when
$k=4$. The sum of the immediate chains is a $(d-1)$-cycle.
It uses only ordinary names by the claim. The union of the two ordinary
lists has size at most $d$ by (1).

To get a nonzero cycle both lists must be the same set of
size exactly $d$ and the cycle must be the whole signed sphere
on these names. Indeed a sphere on at most $d$ symbols has
no other nonzero $(d-1)$-cycle. The all-positive facet is
absent. Indeed in tracing it through enlargements, a first
negative addition would lose at least five names. After each
positive addition, until reaching a $k$-set, the unchanged
positive list has size $d$ and the other list has size at
most $p+1$. Thus a positive cone is used. A negative step
is still impossible after those at most three cones. At the
fourth positive addition the positive side reaches a $k$-set.
A contributing flag must have $p+3$ positive labels, growing
only by positive points since a negative step would repeat
its label. Its first $p+2$ labels miss the negative side and
the last point added, impossible by the bound $p+1$ on
deleting $k-3$ points.

Thus the sum of immediate chains vanishes at each alternating
face of size $2k-8$. For $k\ge5$ assign zero there. In this
window every face of the minimum size is alternating. For
$k=4$ the same vanishing at the empty face means the sum
over all singletons is zero. In either case, summing the
chains over alternating faces starting positive in each dual
dimension gives the usual relation
$$
                   \partial x_j=(1+\tau)x_{j-1}
                      \quad (1\le j\le d),
$$
with $x_d=0$. Alternating parity gives the contradiction
regardless of how many symbols the target has.
