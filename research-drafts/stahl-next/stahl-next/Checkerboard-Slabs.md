# A singleton direction in even dimension

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

Use the [matching cube tests](Matching-Squares.md#an-exact-projection).
For even $n\ge4$, if one direction has exactly one mark, then
$$
                           m\ge 2b_{n-1}+1 .
$$
In particular such a six-cube has at least 33 marks. A direction
without marks gives $m\ge 2b_{n-1}$ in any dimension.

## Assigning the singleton copies

Use the [ordinary curl projection](Curl-Projection.md#the-repair-table-in-every-dimension)
along the distinguished direction $v$, with constants rebased so
$\delta_v=0$. We have $r_v=0$ and can make $g_v=0$. Let $p$ denote
the reduced vertex of the sole vertical mark. Write $g^0,g^1$ for
the horizontal lists on the two slabs. A reduced $j$-edge $e$
has $g^0(e)+g^1(e)=c_{vj}(e)$, which can be one only for the
edge $e_j$ at $p$.

We keep $g^0,g^1$ as the projected bits. Doubly marked reduced
edges are marked in both projections. Every singly marked reduced
edge will be assigned to one projection, with no duplication.
Each direction $j$ can be treated separately. If $c_{vj}=0$
identically, simply keep the original assignments in that
direction, since its projected pair tests are then unchanged.

Otherwise write $e=e_j$ and $e'$ for its reduced antipode.
Only their group can have changed pair tests. Exactly one
original opposite pair is required there and exactly one
projected pair is required. Moreover the original and projected
requirements use the **same** slab at $e$ and opposite slabs
at $e'$. This follows directly by comparing $g^s(e)+g^{1-s}(e')$
to $g^s(e)+g^s(e')$ for $s=0,1$. In particular both $e,e'$
are marked in at least one slab. Keep the assignment of $e$ and
exchange that of $e'$ if singly marked.

On the singly marked $j$-edges form a graph, joining two when
they are parallel sides of a reduced square and their original
marks are in different slabs. Exchange assignments on the entire
component of $e'$ if singly marked, keeping all others. This
preserves the assignment at $e$. Indeed if both are singly marked,
their original marks lie in opposite slabs. But the graph is a
subgraph of the $(n-2)$-cube on the coordinates other than $v,j$.
Every path between $e$ and $e'$ has even length because $n-2$
is even, while the slab changes at each step.

It remains to check the square sums. A square requiring $j$-marks
in both slabs is still covered. Either one $j$-edge was doubly
marked or the two single assignments are exchanged together or
kept together. A square requiring a $j$-mark in exactly one slab
must contain $p$, since $g^0,g^1$ coincide away from edges at $p$.
Thus $e$ is one of its sides. If the marks at $e$ did not already
cover the required slab, its parallel mate originally had a mark
in the other slab from the mark at $e$. That mate either remains
doubly marked or is connected to $e$, hence retains its assignment.
This proves all square tests. The projections together use exactly
$m-1$ marks. In the zero-mark case the slabs have identical bits
and the original marks suffice directly.
