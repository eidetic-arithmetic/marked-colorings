# A class with widely separated four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) at order sixteen,
take maximal families. There is a family $F$ of size $f\le799$ with
**at most two transversal pairs** for which the following holds.
Among $A(F)$, the four-sets with at least four extensions in $F$,
one must remove at least
$$
                   d=\left\lceil\frac{1187-f}{25}\right\rceil
                   \ \ge\ 16
$$
to obtain an intersecting family. In particular there are
$\lceil d/2\rceil$ pairs $X_i,Y_i$ with $X_i\cap Y_i=\varnothing$
and all the $X_i,Y_i$ distinct. If $F$ has even one transversal
pair, the number of such pairs can be increased to $d$.

The [three-block matching](Lower-Three-Blocks.md#theorem) eliminates
the previous exception to this assertion.

## Paying for errors

Write $\delta_F$ for the minimum number of removals from $A(F)$
for intersection. Every four-set has its
demand in the $A(F)$, giving
$\sum_F\delta_F\ge126$ by [four extensions](Lower-Extension.md#theorem).
Thus with $N=7+W\in\{12,13,14,15\}$,
$$
               \sum_F (1365-f-25\delta_F)
                    \le 5187-25\cdot126=2037 .
$$

Suppose the claimed lower bound on removals fails. Take the
[size and error bounds](Lower-Eight-Hundred.md#combining-the-bounds).
Each summand is at least 154. Indeed for sizes $800$–$829$,
$830$–$909$ and $910$–$936$, use respectively thirteen,
twelve and eleven errors. In the other ranges and for
[unavailable](Lower-Four-Lists.md#consequences-for-short-lists-and-centers)
classes we have the following improvements. The rows are disjoint.

| Count | Description | Lower bound on summand |
|---|---|---:|
| $l$ | Larger than 936 | $209-25=184$ |
| $h$ | At most 799 | $1365-1186=179$ |
| $v$ | Unavailable, size 800 through 839 | $536-25\cdot13=211$ |
| $b$ | Unavailable, size at least 840 | $429-25\cdot2=379$ |

In the $v$ row only sizes up to 829 require thirteen errors, so
sizes above 829 give at least $526-25\cdot12=226$. In the last row only the two-four-set
or triangle approximations are needed by
[the previous calculation](Lower-Extension.md#all-colors-together).
All larger-than-936 families are available.

As $h+v+b\ge4$, summing gives
$$
             154N+100+30l+32v+200b\le2037.
$$
This forces $N=12$, $b=0$ and $30l+32v\le89$.
Yet the unadjusted charge $\sum_F(1365-f)$ is at least
$$
            12\cdot429-220l+137h+97v
                 \ \ge\ 5696-220l-40v .
$$
For $l\le1$ we have $v\le2$, and for $l=2$ we have $v=0$.
Both bounds exceed 5187.

## Pairs of traces

In the disjointness graph on $A(F)$ the vertex cover number is
$\delta_F$. A maximal matching has at least half that many edges.
If $P$ is a transversal pair of $F$ then every member of $A(F)$
meets $P$, since a four-set avoiding it has at most two extensions.
The graph is bipartite by separating the two possible singleton
intersections with $P$ and placing isolated vertices arbitrarily.
Use König's theorem for the stronger matching.

Finally the transversal pairs themselves form an intersecting family
by maximality of $F$. A triangle of pairs forces $F$ into the
triangle, whence $A(F)$ is intersecting. With three pairs at a common
center, each four-set of $A(F)$ missing that center contains the
three leaves, giving at most thirteen such four-sets. Removing those
would suffice, also impossible.
