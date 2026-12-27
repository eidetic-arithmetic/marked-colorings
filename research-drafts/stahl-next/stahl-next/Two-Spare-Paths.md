# Two prescribed common points and a prescribed omission

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A tight-path version

For $m=k+1$ the [antipodal one-change question](Cut-Paths.md#relation-to-instability-in-consensus)
is equivalent to the following assertion.

*In every two-coloring of the $k$-sets of $2k+1$ points one can
order $2k$ distinct points so that their $k+1$ consecutive windows
of length $k$ change color at most once.*

This is a Ramsey question for tight paths allowing one transition.
Distinguish a point $x$ in the $2m$-set. The colors at sets
containing $x$ are arbitrary and determine the others. Rotate a
one-change path to a complement to make the exchange of $x$ last,
appending the removed prefix with its sets complemented. Complement
the whole path if needed to start with $x$ present. Delete the last
step and remove $x$ throughout. The resulting $k$-sets are the
consecutive windows on the departing points listed in order followed
by the entering points in order. Conversely add $x$ throughout
such a path and finish by exchanging $x$ for the one unused point.
The endpoints are complementary and at most two changes were possible,
so there is exactly one.

## Necessary configurations at a first failure

Suppose the antipodal question holds at $m-1$ but fails for a
particular coloring at $m$, with $m\ge4$. For instance the
[dimension-nine theorem](Three-Exchanges.md#theorem) supplies the
first hypothesis at $m=10$. Put $p=m-2$ and choose **any**
two-set $R$ and **any** $b\notin R$. There is a geodesic
$$
       X_t=R\cup U_t\quad(0\le t\le p),\qquad
       U_0\cap U_p=\varnothing,\qquad b\notin U_0\cup U_p,
$$
with one color change. Apply the tight-path version in dimension
$m-1$ to the $2p+1$ points outside $R+b$ with colors obtained by
adjoining $R$. A monochromatic path of this length would already
[settle the question](Cut-Paths.md#relation-to-instability-in-consensus).

Write $B$ for the unused pair containing $b$. Name the initial color
large and the other small. For $i\in R$, $j\in B$, consider the four
paths
$$
                 Y^{ij}_t=U_t\cup(R-i+j).
$$
All four start small and end large. Indeed after the original path
in either direction one may make any two exchanges taking $R$ to
$B$. Both have to change color since one change to a complement
is excluded. No $Y^{ij}$ can have just one change. Otherwise
exchange its two common points for its two unused points at the
end, through a different $Y^{i'j'}_p$ with $i'=i$ or $j'=j$.
Both exchanges would have to change color but the intermediate
set is large.

More precisely let $s$ be the first small index on $X$. Each
$Y^{ij}$ has a large set at or before $s$ and a small one at
or after $s-1$. Otherwise go from $X_p$ back to $X_s$, exchange
to $Y^{ij}_s$, go back to $Y^{ij}_0$ and exchange to $X_p^c$,
or do the symmetric construction from $X_0$ through $X_{s-1}$
to $X_0^c$. These would be paths with just one change.

## Repeated names at both ends

If these colors come from a saving as in
[the three-spare lemma](Three-Spare-Paths.md#nine-parallel-paths),
orient the path so $h(X_0)\ge2$. A saving already rules out a
one-change path to a complement by the
[Hamming bound](Three-Spare-Paths.md#paths-with-three-changes).

All two-exchange completions of $X$ have just three changes,
so $d=1$, Hamming bounds are tight and no name changes twice.
There is a same-color step so $h=2,1$ on the large and small sets
throughout. Along $X_0$ to $X_p$ the exchange $u\to v$ drops $e_u$
names and gains $e_v$, with one extra drop on the change. The names
$C$ in both endpoint palettes and $D$ in neither therefore have sizes
$$
                 |C|=e(R)+1,\qquad |D|=e(B)+1.
$$
Write $A_t=P(X_t)\setminus C$. The disjoint sets $A_0,A_p$ have
total size $e(U_0\cup U_p)+1$ and these names stay fixed during
either two-exchange completion.

By tightness at the first exchange, for $t=0,p$ one has
$$
    P(Y^{ij}_t)=A_t\cup(C\setminus L_i^t)\cup H_j^t,
    \qquad L_i^t\subseteq C,\quad H_j^t\subseteq D.
$$
Indeed the intersection with $P(X_t)$ is $P(X_t-i)$ and the union
is $P(X_t+j)$. The sizes are
$$
 |L_i^0|=e_i+1,\quad |L_i^p|=e_i,\qquad
 |H_j^0|=e_j,\quad |H_j^p|=e_j+1.
$$
Write $i',j'$ for the other elements of $R,B$. Complementation gives
$$
         L_i^p=C\setminus L_{i'}^0,\qquad
         H_j^0=D\setminus H_{j'}^p.
$$
Take the two sets of repeated names to be
$L_i^0\cap L_{i'}^0$ and $H_j^p\cap H_{j'}^p$, of sizes
$\alpha,\beta$. Both are nonempty by the sizes, independently of
$i,j$. All these names are absent at $Y^{ij}_0$ and present at
$Y^{ij}_p$. The two $L$-sets at a fixed $i$ have symmetric difference
$2\alpha-1$, and the two $H$-sets at a fixed $j$ have symmetric
difference $2\beta-1$. Thus the endpoint Hamming distance is
$$
            e(U_0\cup U_p)+2\alpha+2\beta-1.
$$
By the stepwise bound **all four** paths $Y^{ij}$ change color
at least $2\alpha+2\beta-1$ times. If one changes only three times,
$\alpha=\beta=1$, its Hamming length equals the endpoint distance,
and no name changes twice on it.
