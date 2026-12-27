# An extra unit per opposite flag gives thirty-one

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The coloring result

Partially color the five-sets of twelve points by three colors,
different on disjoint sites. Suppose each
[active miss](Cone-Squares.md#active-misses-already-occur-in-private-components)
has a private four-face, and no six-set contains all three
colors. **There are at least 90 misses.** Blank six-sets
are allowed and the inactive misses have no restrictions.

More generally keep just the private-face requirement. Write
$M$ for the misses, $G$ for the active misses. At a miss $C$
let $r(C)$ count its six-set extensions with a tricolored
complement. Set
$$
             (v_0,\ldots,v_7)=(0,30,20,28,30,26,12,-24).
$$
Either a private component gives 90 misses or
$$
        180|M|-54|G|+\sum_{C\in M\setminus G} v_{r(C)}
                                 \ge 6\cdot693\cdot31/8 .        \tag{1}
$$
Indeed apply the [exclusive pair count](Exclusive-Flags.md#averaging)
with $\beta=1$ and $t=1/2$ and use the cube inequality below.
The entries in the last row of the table are $54+v_r$.
With no tricolored six-set, (1) gives the result since
$180\cdot89=16020<16112.25$.

## The cube inequality

Every solution of the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube, with $m$ marks and $F$ flagged opposite pairs,
satisfies
$$
                              m+F\ge31 .
$$
By the [28 bound](Curl-Pressure.md#result) and the
[zero-flag bound](Zero-Flags.md#result) it suffices to exclude
$m=28$, $F=1,2$ and $m=29$, $F=1$.

Let $s_i,t_i,u_i=s_i-2t_i$ count marks, flags and marks outside
flags in direction $i$. Use the [light optimized projections](Light-Slabs.md#result).
Projecting along $i$ gives two slabs of price at least twelve
and combined price at most $m-s_i+2t_i$. Thus
$$
     u_i\le m-24,\qquad
     u_i\le m-25\quad\text{if any } t_j \text{ with } j\ne i
                        \text{ is odd}.
$$
The second assertion follows from
[transferring parity](Flag-Equality.md#transferring-parity-back-to-six-dimensions)
at equality. If $F=1$, this gives $m-2=\sum u_i\le6(m-24)-5$,
impossible through $m=29$.

At $m=28$ and $F=2$, equality $\sum u_i=24$ forces all $u_i=4$
and all $t_i$ even. Project the unique axis with two flags and
eight marks. Both slab prices equal twelve. Each transverse
axis had four original marks and no flags, so each
[group of four lifts](Curl-Projection.md#the-repair-table-in-every-dimension)
gives the same projected flag bit in both slabs. A new flag
group needs at least one original transverse mark. At most
two groups on this axis can use just one, since that requires
a boundary of the two vertical flags. Indeed with the internal
orientations aligned, outside the boundary the two vertical
differences vanish. To get both new flag bits one the two
vertical square sums must both be one, requiring a mark on
each of the opposite reduced edges. The groups in this
fixed direction partition the folded vertical vertices
into pairs.

Thus there are at most three projected flags per axis in
each slab. The [price equality theorem](Flag-Equality.md#theorem)
makes this at most two by evenness. Each flagged axis has
no additional marks in either slab, so contributes at most
four to the combined price. An axis without flags contributes
just its four original marks, since we repair only the new flags.
The combined price is therefore at most twenty, contradicting
twenty-four.
